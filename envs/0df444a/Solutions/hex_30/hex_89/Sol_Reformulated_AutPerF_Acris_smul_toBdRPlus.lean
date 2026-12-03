-- Prove2me | solution 1 for Reformulated.AutPerF.Acris.smul_toBdRPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:30:13.459087+00:00
-- url     : https://prove2.me/submissions/e72248b7-46da-4ffc-a299-cd19b1ff5642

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
namespace Acris
theorem _root_.solution (g : G) (x : Acris p R) :
    g • Acris.toBdRPlus p R x = Acris.toBdRPlus p R (g • x) := Acris.map_toBdRPlus _ x
end Acris
end Reformulated.AutPerF
