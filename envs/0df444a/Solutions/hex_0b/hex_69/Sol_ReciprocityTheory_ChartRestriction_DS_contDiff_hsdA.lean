-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.contDiff_hsdA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:28:48.765108+00:00
-- url     : https://prove2.me/submissions/16c2d985-5aab-4c02-bfed-429f2139327b

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA
import Theorems.hex_02.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_contDiff_entryA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution : ContDiff ℝ ∞ (hsdA (n := n)) := by
  unfold hsdA
  refine ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => ?_))
  show ContDiff ℝ ∞ (fun g : Matrix (Fin n) (Fin n) ℂ => ‖g i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2)
  first
  | exact (contDiff_norm_sq ℂ).comp ((contDiff_entryA i j).sub contDiff_const)
  | exact (contDiff_norm_sq ℝ).comp ((contDiff_entryA i j).sub contDiff_const)
end ReciprocityTheory.ChartRestriction.DS
