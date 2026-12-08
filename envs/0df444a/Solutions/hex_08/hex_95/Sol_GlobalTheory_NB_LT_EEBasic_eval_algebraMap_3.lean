-- Prove2me | solution 3 for GlobalTheory.NB.LT.EEBasic.eval_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:26:25.933116+00:00
-- url     : https://prove2.me/submissions/ceb50281-8eda-4cbd-98d9-d7d24bb3b323

import Mathlib
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_c2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfDvdXPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.NB.LT
open GlobalTheory GlobalTheory.NB GlobalTheory.NB.LT GlobalTheory.NB.LT.EEBasic
variable {B : Type} [CommRing B] (b : B)
theorem solution (k : ℕ) (c : B) :
    AdicCompletion.eval (Ideal.span {b}) B k (algebraMap B (AdicCompletion (Ideal.span {b}) B) c)
      = Submodule.Quotient.mk c := by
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
  | (try unfold AdicCompletion.eval; try unfold Ideal.span; try unfold algebraMap; first | rfl | omega | ring | norm_num | simp_all | grind)
