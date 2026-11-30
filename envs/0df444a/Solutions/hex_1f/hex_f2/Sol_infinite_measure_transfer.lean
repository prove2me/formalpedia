-- Prove2me | solution 1 for infinite_measure_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:09.794902+00:00
-- url     : https://prove2.me/submissions/b204607a-6795-4d97-bf7c-539aab4d356d

import Mathlib
import Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
import Definitions.hex_7a.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_Closed
import Definitions.hex_bc.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasureIsomorphismAtInfinity
import Definitions.hex_b9.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_NilpotentMeasureRecursion
import Definitions.hex_15.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MeasInfXfer
import Theorems.hex_02.hex_1f.Thm_Formalism_L2_SG_Pf_MeasInfW_hermitian_measure_closed_form
import Theorems.hex_ac.hex_18.Thm_Formalism_L2_SG_Pf_MeasInfW_hermitian_measure_recursion
import Theorems.hex_94.hex_36.Thm_Formalism_L2_SG_Pf_MeasInfW_measInfXfer_of
import Theorems.hex_d7.hex_12.Thm_Formalism_L2_SG_Pf_MeasInfW_measure_isomorphism_at_infinity
import Theorems.hex_80.hex_5f.Thm_Formalism_L2_SG_Pf_MeasInfW_nilpotent_measure_closed_form
import Theorems.hex_f0.hex_1a.Thm_Formalism_L2_SG_Pf_MeasInfW_nilpotent_measure_recursion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.L2.SG.Pf.MeasInf.InfTransfer :=
  Formalism.L2.SG.Pf.MeasInfW.measInfXfer_of Formalism.L2.SG.Pf.MeasInfW.measure_isomorphism_at_infinity
    Formalism.L2.SG.Pf.MeasInfW.nilpotent_measure_recursion Formalism.L2.SG.Pf.MeasInfW.hermitian_measure_recursion
    Formalism.L2.SG.Pf.MeasInfW.nilpotent_measure_closed_form Formalism.L2.SG.Pf.MeasInfW.hermitian_measure_closed_form
