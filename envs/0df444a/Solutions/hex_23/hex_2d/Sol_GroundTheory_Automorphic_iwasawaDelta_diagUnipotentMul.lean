-- Prove2me | solution 1 for GroundTheory.Automorphic.iwasawaDelta_diagUnipotentMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:49:21.184596+00:00
-- url     : https://prove2.me/submissions/bde21c91-8aa1-4b95-bd47-a47cb53d04fe

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_83.hex_f8.Thm_GroundTheory_Automorphic_iwasawaDelta_mul
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply


attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
namespace GroundTheory.Automorphic
theorem _root_.solution [WellFoundedLT n] [LocallyFiniteOrderBot n]
    (p : diagPosSubgroup n 𝕜 × upperUnipotentSubgroup n 𝕜) :
    iwasawaDelta ((diagUnipotentMul p : upperPosSubgroup n 𝕜) : GL n 𝕜) =
      iwasawaDelta (p.1 : GL n 𝕜) := by
  rw [coe_diagUnipotentMul, iwasawaDelta_mul (diagPosSubgroup_le_upperPosSubgroup p.1.2).1
    p.2.2.1]
  have : iwasawaDelta (p.2 : GL n 𝕜) = 1 := by
    simp [iwasawaDelta, p.2.2.2]
  rw [this, mul_one]
end GroundTheory.Automorphic
