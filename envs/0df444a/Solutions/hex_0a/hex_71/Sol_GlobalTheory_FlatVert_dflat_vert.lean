-- Prove2me | solution 1 for GlobalTheory.FlatVert.dflat_vert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:27:36.653788+00:00
-- url     : https://prove2.me/submissions/dab81638-b4bc-45b1-a8f9-27ab2306a7e7

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivative
import Theorems.hex_b9.hex_09.Thm_GlobalTheory_FlatVert_flatLin_apply
import Theorems.hex_62.hex_49.Thm_GlobalTheory_FlatVert_differentiableAt_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.FlatVert
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FlatVert
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ b ∈ B, ∀ z v : Fin g → ℂ,
    dflat τ (b, z) ((0 : E), v) = flatOf (τ b) v := by
  intro g E _ _ B τ hτ b hb z v
  have hd := differentiableAt_flat hτ hb z
  have hc : HasFDerivAt (fun w : Fin g → ℂ => ((b, w) : Pt E g))
      ((0 : (Fin g → ℂ) →L[ℝ] E).prod (ContinuousLinearMap.id ℝ _)) z :=
    (hasFDerivAt_const b z).prodMk (hasFDerivAt_id z)
  have h2 : HasFDerivAt (flatOf (τ b))
      ((fderiv ℝ (flat τ) (b, z)).comp
        ((0 : (Fin g → ℂ) →L[ℝ] E).prod (ContinuousLinearMap.id ℝ _))) z :=
    hd.hasFDerivAt.comp z hc
  have h3 : HasFDerivAt (flatOf (τ b)) (LinearMap.toContinuousLinearMap (flatLin (τ b))) z :=
    (LinearMap.toContinuousLinearMap (flatLin (τ b))).hasFDerivAt
  have e := congrArg (fun L : (Fin g → ℂ) →L[ℝ] Fl g => L v) (h2.unique h3)
  simpa [dflat, flatLin_apply] using e
end GlobalTheory.FlatVert
