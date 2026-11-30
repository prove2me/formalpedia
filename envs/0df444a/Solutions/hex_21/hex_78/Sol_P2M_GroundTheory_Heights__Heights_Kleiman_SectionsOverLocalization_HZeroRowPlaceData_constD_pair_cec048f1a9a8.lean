-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_constD_pair_cec048f1a9a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:52:33.768133+00:00
-- url     : https://prove2.me/submissions/032544a3-ed99-42ce-867a-d31a8be8e6b3

import Mathlib
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_5b.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPartBis
import Definitions.hex_52.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DegreeOneCellEqChartUpdate
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cellRes faceSign cechD locPart cechCc cechZc mIdealOver
  chartRingOver quotPart secOver GlobalSectionsComparisonStatement)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
theorem _root_.solution {V : Type} [AddCommGroup V] (f : Cell K ι 0 → V) (J : Cell K ι 1) (c : ∀ k, ι k) (k : K)
    (b : ι k) (hb : c k < b) (hJ : J.1 = Function.update (chart c) k {c k, b}) :
    constD K ι V 0 f J = f (cell0 (Function.update c k b)) - f (cell0 c) := by
  have hne : c k ≠ b := hb.ne
  have hJk : J.1 k = {c k, b} := by rw [hJ, Function.update_self]
  have hJl : ∀ l, l ≠ k → J.1 l = {c l} := fun l hl => by rw [hJ, Function.update_of_ne hl]; rfl
  have hsgn : ∑ l ∈ Finset.univ.filter (· < k), ((J.1 l).card - 1) = 0 :=
    Finset.sum_eq_zero fun l hl => by
      rw [hJl l (Finset.mem_filter.mp hl).2.ne]
      simp
  have sgn1 : faceSign J.1 k (c k) = 1 := by
    unfold faceSign
    rw [hsgn, hJk]
    simp [Finset.filter_insert, Finset.filter_singleton, hb.not_gt]
  have sgn2 : faceSign J.1 k b = -1 := by
    unfold faceSign
    rw [hsgn, hJk]
    simp [Finset.filter_insert, Finset.filter_singleton, hb]
  have e1 : Function.update J.1 k (({c k, b} : Finset (ι k)).erase (c k)) = chart (Function.update c k b) := by
    funext l
    by_cases hl : l = k
    · subst hl; simp [chart, hne]
    · rw [Function.update_of_ne hl, hJl l hl]; simp [chart, Function.update_of_ne hl]
  have e2 : Function.update J.1 k (({c k, b} : Finset (ι k)).erase b) = chart c := by
    funext l
    by_cases hl : l = k
    · subst hl; rw [Function.update_self, Finset.erase_insert_of_ne hne]; simp [chart]
    · rw [Function.update_of_ne hl, hJl l hl]; rfl
  unfold constD
  rw [Finset.sum_eq_single k]
  · rw [hJk, Finset.sum_pair hne]
    split_ifs with h1 h2 h2
    · rw [show (⟨_, h1⟩ : Cell K ι 0) = cell0 (Function.update c k b) from Subtype.ext e1,
        show (⟨_, h2⟩ : Cell K ι 0) = cell0 c from Subtype.ext e2, sgn1, sgn2, one_zsmul, neg_one_zsmul,
        sub_eq_add_neg]
    · exact (h2 (by rw [e2]; exact (cell0 c).2)).elim
    · exact (h1 (by rw [e1]; exact (cell0 _).2)).elim
    · exact (h1 (by rw [e1]; exact (cell0 _).2)).elim
  · intro l _ hl
    refine Finset.sum_eq_zero fun i hi => dif_neg ?_
    rintro ⟨h, -⟩
    have := h l
    rw [Function.update_self, hJl l hl] at this
    rw [hJl l hl, Finset.mem_singleton] at hi
    subst hi
    simp at this
  · intro h; exact absurd (Finset.mem_univ k) h
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
