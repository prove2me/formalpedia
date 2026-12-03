-- Prove2me | solution 1 for Reformulated.AutPerF.BcrisPlus.smul_toBdRPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:30:14.522173+00:00
-- url     : https://prove2.me/submissions/e68def32-0d0a-4cb9-90b4-f92834da8bb0

import Mathlib
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_a4.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamLog
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Theorems.hex_5a.hex_33.Thm_Reformulated_AutPerF_Acris_map_toBdRPlus
import Theorems.hex_f2.hex_dc.Thm_Reformulated_AutPerF_BcrisPlus_map_toBdRPlus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open scoped Nat
open Reformulated Reformulated.AutPerF
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [IsDomain R] [ValuationRing R] [CharZero R] [IsAlgClosed (FractionRing R)]
variable {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
  [IsDomain S] [ValuationRing S] [CharZero S] [IsAlgClosed (FractionRing S)]
variable {G : Type*} [Group G] [MulSemiringAction G R]
namespace Reformulated.AutPerF
namespace BcrisPlus
theorem _root_.solution (g : G) (x : BcrisPlus p R) :
    g • BcrisPlus.toBdRPlus p R x = BcrisPlus.toBdRPlus p R (g • x) := BcrisPlus.map_toBdRPlus _ x
end BcrisPlus
end Reformulated.AutPerF
