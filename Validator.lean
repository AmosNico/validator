module

import Strips.Parser
import Validator.Certificate.Parser
import Validator.Certificate.ToDerivation

open STRIPS Validator

public def main : IO UInt32 := do
  try
    let path <- IO.currentDir
    let pt_path := path / "test" / "success-task.txt"
    let ⟨_, pt⟩ <- readPlanningTask pt_path
    IO.println pt
    let certificate_path := path / "test" / "success-certificate.txt"
    IO.println "Parsing bdd file"
    let bdd_path := path / "test" / "success-bdd.bdd"
    let M ← Certificate.parseBddFile bdd_path
    IO.println "Parsing the certificate"
    let C <- Certificate.parse M certificate_path
    IO.println "Verifying the certificate"
    match C.verify with
    | .ok ⟨(), hC, h⟩ =>
      have : PlanningTask.Unsolvable pt := hC.soundness h
      IO.println "The certificate is valid!"
      return 0
    | .error e =>
      IO.println (Std.ToFormat.format e).pretty
      return 1
  catch e =>
    IO.println e
    return 1
