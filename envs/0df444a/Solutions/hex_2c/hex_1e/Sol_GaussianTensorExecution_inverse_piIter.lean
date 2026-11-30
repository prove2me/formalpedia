-- Prove2me | solution 1 for GaussianTensorExecution.inverse_piIter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T08:44:21.80903+00:00
-- url     : https://prove2.me/submissions/59f6ae3f-deb5-4e0e-b6c3-575163fab34a

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Definitions.hex_86.hex_7c.Def_GaussianScalarCircuits
import Definitions.hex_91.hex_85.Def_GaussianTensorExecution
import Theorems.hex_e4.hex_7a.Thm_GaussianTensorExecution_inverse_pi
import Theorems.hex_de.hex_5e.Thm_GaussianTensorExecution_cubePiIter_succ
import Theorems.hex_44.hex_57.Thm_GaussianTensorExecution_cubeMap_id

set_option autoImplicit true
open GaussianTensorExecution
open GaussianParity GaussianSynthesis
namespace GaussianTensorExecution
theorem _root_.solution (k n : Nat) (z : Cube n) :
    inverse n (cubePiIter k n z) = cubePiIter k n (inverse n z) := by
  induction k with
  | zero => simp [cubePiIter,piIter,cubeMap_id]
  | succ k ih => rw [cubePiIter_succ,inverse_pi,ih,← cubePiIter_succ]
end GaussianTensorExecution
