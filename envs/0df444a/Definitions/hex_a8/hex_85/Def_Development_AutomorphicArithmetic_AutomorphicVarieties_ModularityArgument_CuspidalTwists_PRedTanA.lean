-- Prove2me | Definitions.hex_a8.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PRedTanA
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PRedTanA
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T18:53:01.693173+00:00
-- url     : https://prove2.me/theorems/a885b99a-38ec-5d43-b957-6842a20e5a13
-- title:
--   PRed Tan A
-- statement:
--   Definitions and structural lemmas for PRed Tan A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PRedTanA.lean

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_97.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanFlow
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Cu
namespace UpperTheory.V.Cu.ReductionTangentLimit
def xMA (k : Type) [Field k] : M4 k := Matrix.single 1 0 1 - Matrix.single 3 2 1
def cA {O Γ : Type} [CommRing O] [Group Γ] (Φ : Fr O Γ) {k : Type} [Field k] (a : O →+* k) (b : Φ.ι → k) :
    PD Φ.ι Γ k :=
  ⟨(Φ.split a).r, fun v => 1 + b v • xMA k⟩
end UpperTheory.V.Cu.ReductionTangentLimit


