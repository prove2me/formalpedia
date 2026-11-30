-- Prove2me | solution 1 for finite_order_reduction_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:05.863127+00:00
-- url     : https://prove2.me/submissions/6cc7dff9-fc71-4cca-82d9-54f57e54a4c7

import Mathlib
import Definitions.hex_18.hex_ad.Def_Formalism_PeriodIntegrals_FinOrdRedOne
import Definitions.hex_6e.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteOrderReduction_EqOneOfIsOfFinOrder
import Definitions.hex_14.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteOrderReduction_Bridge
import Definitions.hex_3f.hex_a5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FinOrdRedOne
import Theorems.hex_85.hex_a1.Thm_PI_FinOrdRedOne_Bridge_eq_zero_of_forall_dvd
import Theorems.hex_22.hex_03.Thm_PI_FinOrdRedOne_Bridge_maximalIdeal_eq
import Theorems.hex_a7.hex_0b.Thm_PI_FinOrdRedOne_Bridge_natCast_ne_zero
import Theorems.hex_5d.hex_bb.Thm_PI_FinOrdRedOne_Core_eq_one_of_isOfFinOrder


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain PI.FinOrdRedOne
theorem _root_.solution : PI.FinOrdRedOne := by
  intro E _ _ p hp hp3 hU P hpP N β hfin hred
  exact Core.eq_one_of_isOfFinOrder p hp hp3 (Bridge.natCast_ne_zero p hp hU P hpP)
    (Bridge.maximalIdeal_eq p hp hU P hpP) (Bridge.eq_zero_of_forall_dvd p hp hU P hpP) β hfin hred
