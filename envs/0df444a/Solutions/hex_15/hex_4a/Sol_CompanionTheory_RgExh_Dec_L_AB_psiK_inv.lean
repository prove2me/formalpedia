-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.psiK_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:17:52.096444+00:00
-- url     : https://prove2.me/submissions/0d6d0e59-1510-4227-9943-05ce1e1870a3

import Definitions.hex_40.hex_f0.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_HsConjTranspose
import Definitions.hex_d2.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs
import Theorems.hex_eb.hex_d8.Thm_CompanionTheory_RgExh_Dec_L_AB_hs_mul_K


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
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution (q : Matrix (Fin n) (Fin n) ℂ → ℂ) (w : ℝ) (g : S7.UJ ε) (k : S7.KG ε) :
    PsiK ε q w (S7.toM g * S7.toMK k) = PsiK ε q w (S7.toM g) := by
  unfold PsiK
  rw [hs_mul_K]
  congr 1
  have e : ∀ k' : S7.KG ε, S7.toM g * S7.toMK k * S7.toMK k' = S7.toM g * S7.toMK (k * k') := by
    intro k'
    rw [Matrix.mul_assoc]
    rfl
  simp_rw [e]
  exact (Equiv.mulLeft k).iSup_comp (g := fun k' => ‖q (S7.toM g * S7.toMK k')‖ₑ ^ 2)
end CompanionTheory.RgExh.Dec.L.AB
