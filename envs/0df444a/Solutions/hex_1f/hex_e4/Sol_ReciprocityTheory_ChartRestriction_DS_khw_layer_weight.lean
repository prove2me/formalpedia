-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.khw_layer_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:27:10.554061+00:00
-- url     : https://prove2.me/submissions/932ed2ce-b92f-4200-85f1-ed4fda508df5

import Definitions.hex_e4.hex_cb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_PositionPrependMemNoncompactPositionSubmodule
import Definitions.hex_43.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_Weights
import Definitions.hex_7a.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerOrth
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_5c.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerWeight
import Theorems.hex_d3.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_lift_layer
import Theorems.hex_20.hex_e9.Thm_ReciprocityTheory_ChartRestriction_DS_bAct_apply
import Theorems.hex_a3.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_khw_big_weight
import Theorems.hex_fa.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_layer_khw_decomp
import Theorems.hex_14.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_mem_ncV_iff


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
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {lam : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (k : ℕ) {μ : Fin n → ℝ} {w : M}
    (hw : w ∈ layer ε E V k) (hw0 : w ≠ 0) (hμ : IsKHWVec ε E μ w) :
    ∃ j ≤ k, IsNCSum ε j (μ - lowK ε lam) := by
  classical
  obtain ⟨w₀, hw₀V, hw₀, ws, hsum, hws⟩ := layer_khw_decomp hE hU hV.1 hV.2.1 hw hμ
  by_cases h0 : w₀ = 0
  · have hex : ∃ j, ws j ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hw0
      rw [hsum, h0]
      simp [hc]
    obtain ⟨j, hj⟩ := hex
    obtain ⟨hj1, hj2, hj3⟩ := hws j
    obtain ⟨P, hPN, hP0, hPk, -⟩ := lift_layer hE hU hV.1 hV.2.1 hj1 hj2 hj3 hj
    exact ⟨(j : ℕ) + 1, by omega, khw_big_weight hE hV hPN hP0 hPk⟩
  ·
    let F : Big n 0 M := WithLp.toLp 2 (fun _ => w₀)
    have hF : ∀ κ, F κ = w₀ := fun κ => rfl
    have hFN : F ∈ ncV ε V 0 := by
      rw [mem_ncV_iff]
      intro κ
      simp [hF, hw₀V]
    have hF0 : F ≠ 0 := by
      intro hF'
      apply h0
      have := congrArg (fun G : Big n 0 M => G (fun i => i.elim0)) hF'
      simpa [hF] using this
    have hFk : IsKHWVec ε (bAct E 0) μ F := by
      constructor
      · intro a
        ext κ
        rw [bAct_apply]
        simp [hF, hw₀.1 a]
      · intro a b hab hε
        ext κ
        rw [bAct_apply]
        simp [hF, hw₀.2 a b hab hε]
    exact ⟨0, Nat.zero_le _, khw_big_weight hE hV hFN hF0 hFk⟩
end ReciprocityTheory.ChartRestriction.DS
