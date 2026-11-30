-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_blockMapC_mem_8e254b521718
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:23:37.949344+00:00
-- url     : https://prove2.me/submissions/be7064c6-be7b-4996-b053-6b3ceed72e47

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_33.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResNullForm
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_64.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageMetrics
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_be.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageDatum
import Theorems.hex_68.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_eval_blockSubst_76f21aae2a23
import Theorems.hex_48.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_blockSubst_mem_7df0dcea995d
import Theorems.hex_fb.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_blockMapC_N_bce3a013a499

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageDatum
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]
variable {r : ℕ} {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix (Fin r)) (ι k₀) ℤ}
  {N : Matrix (ι k₀) (Ix (Fin r)) ℤ} {x : Ix (Fin r) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageDatum
theorem _root_.solution (hB : IsBlockImage y k₀ M N x) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) :
    blockMapC k₀ M z ∈ mcPts (ι := GlobalTheory (Fin r)) (coordIdeal ℤ x) := by
  refine ⟨fun k => ?_, fun f hf => ?_⟩
  · cases k
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hz.1 k₀
    apply hi
    rw [← blockMapC_N hB hz i]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨⟨⟩, j⟩ := j
    rw [h j, mul_zero]
  · rw [← eval_blockSubst]
    exact hz.2 _ (blockSubst_mem hB hf)
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageDatum
