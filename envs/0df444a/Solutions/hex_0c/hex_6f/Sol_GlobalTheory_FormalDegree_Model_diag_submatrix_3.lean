-- Prove2me | solution 3 for GlobalTheory.FormalDegree.Model.diag_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:48.658492+00:00
-- url     : https://prove2.me/submissions/b72308d8-ebb1-4ca0-9cc2-79db6b70e830

import Mathlib
import Definitions.hex_f4.hex_49.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__SubmatrixMemUJsetIff_2a19d0d76c348cec
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_c7.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__UnitaryOneOneChambers_bcbffca318838353
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.FormalDegree GlobalTheory.FormalDegree.Model
theorem solution {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin n → ℂ) (a : Fin n) :
    (Matrix.diagonal d).submatrix π.symm π.symm (π a) (π a) = d a := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Matrix.diagonal; try unfold submatrix; try unfold symm; first | rfl | omega | ring | norm_num | simp_all | grind)
