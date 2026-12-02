-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.ot0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:16:46.409847+00:00
-- url     : https://prove2.me/submissions/c1e4847c-c782-4aba-9191-7f0319522457

import Definitions.hex_59.hex_37.Def_ReciprocityTheory_L2DbarEstimates_JacobianInterpolationStatement
import Definitions.hex_18.hex_3f.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Imports
import Definitions.hex_24.hex_96.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_InhHasFDerivAtNormSq
import Definitions.hex_9f.hex_47.Def_ReciprocityTheory_L2DbarEstimates_Mollifiers_Imports
import Definitions.hex_bb.hex_7a.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_Imports
import Definitions.hex_a8.hex_3f.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_RegBall
import Definitions.hex_53.hex_2f.Def_ReciprocityTheory_L2DbarEstimates_MinimalSolutions_HilbertLemmas
import Definitions.hex_1f.hex_8a.Def_ReciprocityTheory_L2DbarEstimates_BasicIdentity_ImportsAlt
import Definitions.hex_c7.hex_91.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_HStatementOf
import Definitions.hex_9b.hex_c7.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_Closed
import Definitions.hex_b7.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_Imports
import Definitions.hex_fb.hex_25.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Imports
import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
import Theorems.hex_41.hex_82.Thm_ReciprocityTheory_L2DbarEstimates_regMAll
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_b6.hex_70.Thm_ReciprocityTheory_L2DbarEstimates_C_mvDiv
import Theorems.hex_2c.hex_07.Thm_ReciprocityTheory_L2DbarEstimates_F_cutoff
import Theorems.hex_e1.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_F_evalNeed
import Theorems.hex_5c.hex_f5.Thm_ReciprocityTheory_L2DbarEstimates_F_holoClosedNeed
import Theorems.hex_0f.hex_be.Thm_ReciprocityTheory_L2DbarEstimates_I_applyTw
import Theorems.hex_30.hex_20.Thm_ReciprocityTheory_L2DbarEstimates_I_basic
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_ee.hex_f7.Thm_ReciprocityTheory_L2DbarEstimates_I_cutoff
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_c5.hex_f0.Thm_ReciprocityTheory_L2DbarEstimates_I_evLevi
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed
import Theorems.hex_a7.hex_37.Thm_ReciprocityTheory_L2DbarEstimates_I_localData
import Theorems.hex_2f.hex_16.Thm_ReciprocityTheory_L2DbarEstimates_I_logLevi
import Theorems.hex_a8.hex_be.Thm_ReciprocityTheory_L2DbarEstimates_I_ot0
import Theorems.hex_a5.hex_a3.Thm_ReciprocityTheory_L2DbarEstimates_I_polar
import Theorems.hex_e5.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_shellBound
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_02.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_I_twistLevi
import Theorems.hex_47.hex_40.Thm_ReciprocityTheory_L2DbarEstimates_I_vanish
import Theorems.hex_90.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_chain
import Theorems.hex_eb.hex_51.Thm_ReciprocityTheory_L2DbarEstimates_cvx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open MeasureTheory
namespace ReciprocityTheory.L2DbarEstimates
theorem _root_.solution (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] : JacobianInterpolationStatement n M := by
  have hB := I.basic n M
  have hTL : I.TwistLeviStatement n M :=
    I.twistLevi n M (I.logLevi n M (I.evLevi n M) (chain n M)) (chain n M) hB
  have hA : I.ApplyStatement n M := I.applyTw n M (tw n M) hTL (I.dual n M hTL hB) hB
  have hF : I.FixedStatement n M :=
    I.fixed n M hA hB (I.vanish n C.mv C.mvDiv) (F.holoClosedNeed n M (regMAll n M))
      (F.evalNeed n M C.mv) (fun H _ _ _ => cvx H)
  exact I.ot0 n M hF (I.shellBound n M (I.polar n) (I.cov n)) (I.localData n M) I.cutoff
end ReciprocityTheory.L2DbarEstimates
