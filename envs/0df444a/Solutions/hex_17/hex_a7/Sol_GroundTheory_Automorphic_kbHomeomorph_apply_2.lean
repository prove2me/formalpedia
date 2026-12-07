-- Prove2me | solution 2 for GroundTheory.Automorphic.kbHomeomorph_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:27.778512+00:00
-- url     : https://prove2.me/submissions/4c06724d-8f31-4ea1-98c3-ebf5e2346c1b

import Mathlib
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_77.hex_83.Def_GroundTheory_AutomorphicForms_RealGroupsHaar
import Definitions.hex_80.hex_5c.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawaHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n]
theorem solution (p : unitaryGroup n 𝕜 × upperPosSubgroup n 𝕜) :
    kbHomeomorph p = Unitary.toUnits p.1 * p.2 := by 
  rfl
