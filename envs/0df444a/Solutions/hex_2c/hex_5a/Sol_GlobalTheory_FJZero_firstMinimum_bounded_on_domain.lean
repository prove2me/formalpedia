-- Prove2me | solution 1 for GlobalTheory.FJZero.firstMinimum_bounded_on_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:05:23.301702+00:00
-- url     : https://prove2.me/submissions/79a59d96-8d61-4157-b48c-08dbe5458f5e

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MahlerCompactness
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Theorems.hex_6c.hex_5d.Thm_GlobalTheory_FJZero_firstMinimum_eq_zero_of_rank_zero
import Theorems.hex_53.hex_df.Thm_GlobalTheory_ClosedDiscontinuity_firstMinimum_invariant_continuous_pos_on_frames
import Theorems.hex_1b.hex_db.Thm_GlobalTheory_FlagMahler_mahler_compactness
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.FD
open scoped Pointwise
open GlobalTheory GlobalTheory.FJZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FJZero
theorem _root_.solution (X : Data E r) : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ X.dom, X.la1 x ≤ B := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, one_pos, fun x _ => by rw [firstMinimum_eq_zero_of_rank_zero]; exact zero_le_one⟩
  obtain ⟨hinv, hcont, -⟩ := ClosedDiscontinuity.firstMinimum_invariant_continuous_pos_on_frames r X hr
  obtain ⟨K, hK, hKd, hcov⟩ := FlagMahler.mahler_compactness r X 1 one_pos
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (hcont.mono hKd)).bddAbove
  refine ⟨max B 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  rcases le_total 1 (X.la1 x) with h | h
  · obtain ⟨γ, hγ, b, hb, hmem⟩ := hcov x hx h
    rw [← hinv γ hγ x hx b hb]
    exact le_max_of_le_left (hB ⟨_, hmem, rfl⟩)
  · exact le_max_of_le_right h
end GlobalTheory.FJZero
