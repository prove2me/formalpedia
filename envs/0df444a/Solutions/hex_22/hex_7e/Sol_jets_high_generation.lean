-- Prove2me | solution 1 for jets_high_generation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T16:01:10.17595+00:00
-- url     : https://prove2.me/submissions/d5f9c004-7fdc-4fcc-9540-cd6ee59ae169

import Definitions.hex_88.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_GlueHoldsVar
import Definitions.hex_49.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_HighGOf
import Definitions.hex_aa.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_ChainSt
import Definitions.hex_cf.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_InvOmega
import Definitions.hex_fe.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_FirstJetIntegralGeneralHolds
import Definitions.hex_c4.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_SecondJetIntegralGeneralHolds
import Definitions.hex_65.hex_c5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_JetsPhW
import Theorems.hex_1c.hex_c9.Thm_PI_JetsPhW_W_derivative_chain_rule
import Theorems.hex_69.hex_2c.Thm_PI_JetsPhW_W_derivative_integral
import Theorems.hex_46.hex_b8.Thm_PI_JetsPhW_W_derivative_self
import Theorems.hex_f1.hex_e0.Thm_PI_JetsPhW_W_evaluation_at_zero
import Theorems.hex_90.hex_f2.Thm_PI_JetsPhW_W_highG_of
import Theorems.hex_38.hex_ff.Thm_PI_JetsPhW_W_jet_derivative_integrality
import Theorems.hex_a5.hex_18.Thm_PI_JetsPhW_W_log_derivative_integral_jet_integrality
import Theorems.hex_c6.hex_a1.Thm_PI_JetsPhW_W_pderiv_subst_ne
import Theorems.hex_bd.hex_e0.Thm_PI_JetsPhW_W_pderiv_subst_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.JetsPhW.HighG :=
  PI.JetsPhW.W.highG_of PI.JetsPhW.W.derivative_chain_rule PI.JetsPhW.W.derivative_self
    PI.JetsPhW.W.pderiv_subst_ne PI.JetsPhW.W.pderiv_subst_self PI.JetsPhW.W.evaluation_at_zero
    PI.JetsPhW.W.jet_derivative_integrality PI.JetsPhW.W.log_derivative_integral_jet_integrality PI.JetsPhW.W.derivative_integral
