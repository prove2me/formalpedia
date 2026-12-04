-- Prove2me | solution 1 for P2M_GlobalTheory_QLog_Chart_ev__inL_42e75e75b6e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:56.406478+00:00
-- url     : https://prove2.me/submissions/ead91a9f-ad56-455e-894f-788c9b9d19df

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_2f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHausdorffOfProjective
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_CEval_isEval_comp
import Theorems.hex_8c.hex_34.Thm_GlobalTheory_CEval_eval_subst
import Theorems.hex_e6.hex_cd.Thm_P2M_GlobalTheory_QLog_Chart_isHausdorff__13552c5ea732

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Chart
open GlobalTheory.CEval
variable {p : ℕ} {O : Type} [CommRing O] [IsHausdorff (Ideal.span {(p : O)}) O]
  {G : PDivGroup p O} {d : ℕ} (c : _root_.GlobalTheory.QLog.Chart G d)
namespace GlobalTheory.QLog.Chart
theorem _root_.solution (n : ℕ) (s : MvPowerSeries (Fin d) O) :
    c.ev₂ n (inL s) = c.ev n s ⊗ₜ[O] (1 : G.A n) := by
  haveI := isHausdorff₂ G n
  have h := isEval_comp p (c.isEval n) (Algebra.TensorProduct.includeLeft (R := O) (S := O)
    (A := G.A n) (B := G.A n))
  rw [inL, eval_subst p (c.isEval₂ n) (fun i => X (Sum.inl i))
    ((Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := G.A n) (B := G.A n)).comp (c.ev n))
    (fun _ => constantCoeff_X _) ?_ s]
  · rfl
  exact ⟨fun j => (h.1 j).trans ((c.isEval₂ n).1 (Sum.inl j)).symm, h.2⟩
end GlobalTheory.QLog.Chart
