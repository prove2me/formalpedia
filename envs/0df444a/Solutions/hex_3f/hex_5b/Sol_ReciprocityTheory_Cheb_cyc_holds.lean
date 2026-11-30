-- Prove2me | solution 1 for ReciprocityTheory.Cheb.cyc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:51:48.008912+00:00
-- url     : https://prove2.me/submissions/e2cf59ce-cd25-43fc-a213-1f301c98da94

import Definitions.hex_44.hex_d0.Def_ReciprocityTheory_Chebotarev_CycStatement
import Definitions.hex_eb.hex_e8.Def_ReciprocityTheory_Chebotarev_CasimirPowerSurjectiveSymmetric
import Definitions.hex_2d.hex_3d.Def_ReciprocityTheory_Chebotarev_NoWind
import Definitions.hex_8a.hex_60.Def_ReciprocityTheory_Chebotarev_CycOrth
import Definitions.hex_17.hex_80.Def_ReciprocityTheory_Chebotarev_CycTail
import Definitions.hex_b8.hex_e9.Def_ReciprocityTheory_Chebotarev_ChebyshevLambdaSubPsiBounded
import Definitions.hex_fb.hex_8e.Def_ReciprocityTheory_Chebotarev_SummableGfun
import Definitions.hex_0a.hex_be.Def_ReciprocityTheory_Chebotarev_PowerSeriesDiagonalLinear
import Definitions.hex_77.hex_2d.Def_ReciprocityTheory_Chebotarev_TendstoLogOneDivSubOne
import Theorems.hex_4e.hex_a7.Thm_ReciprocityTheory_Cheb_cyc_of
import Theorems.hex_3e.hex_9f.Thm_ReciprocityTheory_Cheb_affine_proper_base_change
import Theorems.hex_3a.hex_75.Thm_ReciprocityTheory_Cheb_casimirPower_surjective_symmetric
import Theorems.hex_ea.hex_36.Thm_ReciprocityTheory_Cheb_chebyshev_log_bounded
import Theorems.hex_59.hex_31.Thm_ReciprocityTheory_Cheb_k_holds
import Theorems.hex_37.hex_ab.Thm_ReciprocityTheory_Cheb_power_series_diagonal_linear
import Theorems.hex_a6.hex_14.Thm_ReciprocityTheory_Cheb_proper_base_change
import Theorems.hex_1c.hex_8f.Thm_ReciprocityTheory_Cheb_smoothMap_seminorm_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
open ReciprocityTheory ReciprocityTheory.Cheb
namespace ReciprocityTheory.Cheb
theorem _root_.solution : CycStatement :=
  cyc_of affine_proper_base_change proper_base_change casimirPower_surjective_symmetric chebyshev_log_bounded smoothMap_seminorm_bound k_holds power_series_diagonal_linear
end ReciprocityTheory.Cheb
