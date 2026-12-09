-- Prove2me | solution 1 for GlobalTheory.LiftAndFactorization.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:31.909467+00:00
-- url     : https://prove2.me/submissions/c34ce733-9711-49b5-a2c2-e1b3f6d49adf

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_97.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraTer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_79.hex_d6.Thm_GlobalTheory_ZH_TestMap_ne_zero_iff
import Theorems.hex_0a.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_log
import Theorems.hex_7a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_zero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LiftAndFactorization
open Formalism.L2.Pj
namespace GlobalTheory.LiftAndFactorization
theorem _root_.solution (T : CDVR) (x : T.Fr) (hx : x ≠ 0 → vV T.V x = 0) :
    ∃ b : T.V, algebraMap T.V T.Fr b = x := by
  by_cases h0 : x = 0
  · exact ⟨0, by rw [h0, map_zero]⟩
  apply IsDiscreteValuationRing.exists_lift_of_le_one
  have hne : (IsDiscreteValuationRing.maximalIdeal T.V).valuation T.Fr x ≠ 0 :=
    (Valuation.ne_zero_iff _).2 h0
  have hlog : WithZero.log ((IsDiscreteValuationRing.maximalIdeal T.V).valuation T.Fr x) = 0 := by
    have := hx h0
    unfold vV valV at this
    exact neg_eq_zero.1 this
  have := WithZero.exp_log hne
  rw [hlog, WithZero.exp_zero] at this
  exact this.ge
end GlobalTheory.LiftAndFactorization
