-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.third_part_of_final_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:11:58.183607+00:00
-- url     : https://prove2.me/submissions/f4de1738-c098-40e2-83c9-fe53a2004524

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_e7.hex_72.Thm_Formalism_MainNotions_BridgeLemma_third_part_of_refined_estimates
import Theorems.hex_59.hex_0b.Thm_P2M_Formalism_MainNotions_BridgeLemma_StepsC__of_last_c58922f2e77b
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (cε C₁ c₁ A A₂ : ℝ) (hcε : 0 < cε) (hcε2 : cε ≤ 1 / 2) (hC₁ : 1 ≤ C₁) (hc₁ : 0 < c₁)
    (hA : 1 ≤ A) (hA₂ : 0 ≤ A₂) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ n₁ : ℕ, ∀ Cb : ℝ, ∃ C₂ : ℝ, ∀ (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (C cb : ℝ),
      n₁ ≤ n₀ → C₂ ≤ C → adm2 D → DiscreteSeriesDecayBound D → Conclusion2 D n₀ A Cb → StepsC'' n₀ A C cb c₁ A₂ cε C₁ →
      PointsLemma D n₀ A C c' cb := by
  obtain ⟨c', hc', n₁, h⟩ := third_part_of_refined_estimates cε C₁ c₁ A A₂ hcε hcε2 hC₁ hc₁ hA hA₂
  obtain ⟨C₃, h3⟩ := StepsC'_of_last
  refine ⟨c', hc', max n₁ 1, fun Cb => ?_⟩
  obtain ⟨C₂, h⟩ := h Cb
  refine ⟨max C₂ C₃, fun D n₀ C cb hn hC h2 hdec hb hS => ?_⟩
  exact h D n₀ C cb (le_trans (le_max_left _ _) hn) (le_trans (le_max_left _ _) hC) hdec hb
    (h3 D n₀ A Cb C cb c₁ A₂ cε C₁ (le_trans (le_max_right _ _) hn) (le_trans (le_max_right _ _) hC) h2 hb hS)
end Formalism.MainNotions.BridgeLemma
