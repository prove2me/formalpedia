-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.casimir_gap_at_noncompact_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:38:03.463793+00:00
-- url     : https://prove2.me/submissions/1ed1977a-f300-4778-b850-01e3d8ff8f58

import Definitions.hex_5d.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBound
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Theorems.hex_a2.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_k_highest_weight_layer_decomp
import Theorems.hex_08.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_isNCSum_zero
import Theorems.hex_1f.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_khw_layer_weight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {lam : Fin n → ℝ} {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hmono : StrictAnti lam) {h : ℝ} (hh : GapAtLeast ε lam h)
    (hbig : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h) {μ : Fin n → ℝ} {w : M}
    (hw : w ∈ genSub E V) (hw0 : w ≠ 0) (hμ : IsKHWVec ε E μ w) (hne : μ ≠ lowK ε lam) :
    ∃ j : ℕ, IsNCSum ε (j + 1) (μ - lowK ε lam) ∧ 0 < h - n + 1 ∧
      casValK ε (lowK ε lam) + 2 * ((j : ℝ) + 1) * (h - n + 1) ≤ casValK ε μ := by
  obtain ⟨w₀, hw₀, -, m, ws, hsum, hws⟩ := k_highest_weight_layer_decomp hE hU hV hc hmono hh hbig hw hμ
  by_cases hex : ∃ j, ws j ≠ 0
  · obtain ⟨j, hj⟩ := hex
    exact ⟨j, (hws j).2 hj⟩
  · simp only [not_exists, not_not] at hex
    exfalso
    have hww : w = w₀ := by simp [hsum, hex]
    have hw0' : w₀ ≠ 0 := hww ▸ hw0
    have hμ' : IsKHWVec ε E μ w₀ := hww ▸ hμ
    obtain ⟨j, hj, hnc⟩ := khw_layer_weight hE hU hV 0 (show w₀ ∈ layer ε E V 0 from hw₀) hw0' hμ'
    have hj0 : j = 0 := by omega
    subst hj0
    exact hne (sub_eq_zero.1 (isNCSum_zero.1 hnc))
end ReciprocityTheory.ChartRestriction.DS
