-- Prove2me | solution 1 for Reformulated.AutPerF.BcrisPlus.smul_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:41:11.347532+00:00
-- url     : https://prove2.me/submissions/5c11309f-c4bc-4f80-85ef-d12642be7c33

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap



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
namespace BcrisPlus
theorem _root_.solution (g : G) (x : Acris p R) :
    g • algebraMap _ (BcrisPlus p R) x = algebraMap _ _ (g • x) := BcrisPlus.map_algebraMap _ x
end BcrisPlus
end Reformulated.AutPerF
