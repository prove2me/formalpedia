-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.level_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:29:57.612293+00:00
-- url     : https://prove2.me/submissions/5546f80d-7d9e-424d-8911-cd43045ead49

import Definitions.hex_50.hex_6c.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_LineCurve
import Definitions.hex_47.hex_ce.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_AbsoluteL2OfLineChain
import Theorems.hex_a6.hex_02.Thm_CompanionTheory_RgExh_Dec_L_AB_one_le_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {m : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {ν : ∀ j, Measure (PSub ε (A j))} {τ : Fin m → S7.UJ ε → ℝ}
    {r : Fin m → ℝ} {Z : Fin m → Finset ℂ} {M c₁ R₀ C : ℝ}
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution (hn : 0 < n) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) {s s' : ℝ} (h : s' ≤ s) (hf : LevelF ε f s) :
    LevelF ε f s' := by
  unfold LevelF at *
  refine lt_of_le_of_lt (lintegral_mono fun g => ?_) hf
  gcongr
  exact one_le_hs hn g
end CompanionTheory.RgExh.Dec.L.AB
