-- Prove2me | solution 1 for GlobalTheory.T.log_metric_gradient_form_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:39:30.56083+00:00
-- url     : https://prove2.me/submissions/526a9441-83d9-4c8b-9548-4bf5fa011132

import Mathlib
import Definitions.hex_7c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBound
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_df.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBoundStatement
import Theorems.hex_65.hex_62.Thm_GlobalTheory_InterpCurv_weightBound_cutWeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Cμ CP κ : ℝ) (χ : ℝ → ℝ), 2 * Cμ + 2 < κ → IsCutoff χ → ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] (U : Set (ι → ℂ)) (r : (ι → ℂ) → ℝ) (G : (ι → ℂ) → Matrix ι ι ℂ), 0 ≤ Cμ → IsOpen U → ContDiffOn ℝ ∞ r U → (∀ z ∈ U, Real.exp 1 ≤ r z) → (∀ z ∈ U, (G z).PosSemidef) → (∀ z ∈ U, FormLe (fun ξ η => gradForm r z ξ η / ((r z : ℂ) ^ 2)) fun ξ η => CP * formOf (G z) ξ η) → (∀ z ∈ U, FormAbsLe (ddc (fun x => Real.log (r x)) z) CP (formOf (G z))) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ R : ℝ, 2 ≤ R → WeightBound K Cμ U r (fun z => t * cutWeight χ κ R r z) G := by
  first | exact @GlobalTheory.InterpCurv.weightBound_cutWeight | exact GlobalTheory.InterpCurv.weightBound_cutWeight | (intros; apply GlobalTheory.InterpCurv.weightBound_cutWeight <;> assumption)
end _root_.GlobalTheory.T
