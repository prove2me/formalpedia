-- Prove2me | solution 1 for Reformulated.AutPerF.BdRPlus.smul_mem_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:26.755347+00:00
-- url     : https://prove2.me/submissions/b1cba89a-a503-4c27-bb13-c1ff2868bfc6

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Theorems.hex_bf.hex_1d.Thm_Reformulated_AutPerF_BdRPlus_map_mem_fil
import Theorems.hex_f3.hex_1d.Thm_Reformulated_AutPerF_BdR_map_mem_fil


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
open Reformulated Reformulated.AutPerF
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] {G : Type*} [Group G] [MulSemiringAction G R]
variable [Fact ¬IsUnit (p : R)]
variable [IsAdicComplete (span {(p : R)}) R]
namespace Reformulated.AutPerF
namespace BdRPlus
theorem _root_.solution (g : G) {n : ℕ} {x : BdRPlus p R} (hx : x ∈ BdRPlus.fil p R n) :
    g • x ∈ BdRPlus.fil p R n := BdRPlus.map_mem_fil _ hx
end BdRPlus
end Reformulated.AutPerF
