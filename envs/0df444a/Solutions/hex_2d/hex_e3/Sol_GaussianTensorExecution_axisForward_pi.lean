-- Prove2me | solution 1 for GaussianTensorExecution.axisForward_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T08:44:21.667798+00:00
-- url     : https://prove2.me/submissions/3d3e3bbf-b083-4538-9371-5d9a9785db89

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Definitions.hex_86.hex_7c.Def_GaussianScalarCircuits
import Definitions.hex_91.hex_85.Def_GaussianTensorExecution
import Theorems.hex_ce.hex_1b.Thm_GaussianTensorExecution_cubePi_add
import Theorems.hex_cc.hex_8c.Thm_GaussianTensorExecution_cubePi_I
import Theorems.hex_5a.hex_76.Thm_GaussianParity_GInt_ext


set_option autoImplicit true
open GaussianTensorExecution
open GaussianParity GaussianSynthesis
namespace GaussianTensorExecution
theorem _root_.solution (n : Nat) (z : Cube n × Cube n) :
    axisForward n (cubePi n z.1,cubePi n z.2) =
      (cubePi n (axisForward n z).1,cubePi n (axisForward n z).2) := by
  apply Prod.ext <;> simp only [axisForward,cubePi_add,cubePi_I]
end GaussianTensorExecution
