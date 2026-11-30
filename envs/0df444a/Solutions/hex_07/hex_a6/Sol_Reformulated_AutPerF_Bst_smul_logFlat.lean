-- Prove2me | solution 1 for Reformulated.AutPerF.Bst.smul_logFlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:50:23.422681+00:00
-- url     : https://prove2.me/submissions/c7e271cf-61eb-499a-b5d3-379108afbc35

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat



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
namespace Bst
theorem _root_.solution (g : G) (ϖ : PFlat p R) :
    g • Bst.logFlat ϖ = Bst.logFlat (g • ϖ) := Bst.map_logFlat _ _ ϖ
end Bst
end Reformulated.AutPerF
