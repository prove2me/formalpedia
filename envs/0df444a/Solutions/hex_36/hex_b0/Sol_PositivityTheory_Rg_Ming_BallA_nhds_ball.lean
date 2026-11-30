-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.nhds_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:17:48.618321+00:00
-- url     : https://prove2.me/submissions/57b9ea14-28a2-4db6-968f-1c0decb31981

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_3a.hex_4a.Thm_PositivityTheory_Rg_Ming_BallA_exists_small
import Theorems.hex_51.hex_f8.Thm_PositivityTheory_Rg_Ming_BallA_prod_le
import Theorems.hex_90.hex_be.Thm_PositivityTheory_Rg_Ming_BallA_nhds_entry
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.BallA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}
namespace PositivityTheory.Rg.Ming.BallA
theorem _root_.solution (x₀ : Matrix (Fin n) (Fin r) k) {U : Set (Matrix (Fin n) (Fin r) k)} (hU : U ∈ nhds x₀) :
    ∃ c : kˣ, valuation k (c : k) < 1 ∧ ballM c x₀ ⊆ U := by
  obtain ⟨t, ht, hsub⟩ := nhds_entry x₀ hU
  have h2 : ∀ p : Fin n × Fin r, ∃ c : kˣ, valuation k (c : k) < 1 ∧
      {y : k | valuation k (y - x₀ p.1 p.2) ≤ valuation k (c : k)} ⊆ t p.1 p.2 :=
    fun p => exists_small _ (ht p.1 p.2)
  choose cc hcc1 hcc2 using h2
  obtain ⟨c₁, hc₁, -⟩ := exists_small (0 : k) (Filter.univ_mem (f := nhds (0 : k)))
  refine ⟨c₁ * ∏ p, cc p, ?_, fun x hx => hsub x fun i l => hcc2 (i, l)
    (show valuation k (x i l - x₀ i l) ≤ valuation k (cc (i, l) : k) from ?_)⟩
  · rw [Units.val_mul, map_mul]
    exact (mul_le_of_le_one_right' (by
      rw [Units.coe_prod, map_prod]; exact Finset.prod_le_one' fun j _ => (hcc1 j).le)).trans_lt hc₁
  · refine (hx i l).trans ?_
    rw [Units.val_mul, map_mul]
    exact (mul_le_of_le_one_left' hc₁.le).trans (prod_le _ _ (fun j => (hcc1 j).le) (Finset.mem_univ _))
end PositivityTheory.Rg.Ming.BallA
