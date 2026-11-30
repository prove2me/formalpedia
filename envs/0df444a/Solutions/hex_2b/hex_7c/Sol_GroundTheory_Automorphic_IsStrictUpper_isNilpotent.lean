-- Prove2me | solution 1 for GroundTheory.Automorphic.IsStrictUpper.isNilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:33:53.321728+00:00
-- url     : https://prove2.me/submissions/daaaec26-78f2-4ce7-a003-9640dee63039

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups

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
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
namespace GroundTheory.Automorphic
namespace IsStrictUpper
theorem _root_.solution {X : Matrix n n 𝕜} (hX : IsStrictUpper X) : IsNilpotent X :=
  ⟨_, hX.pow_card_eq_zero⟩
end IsStrictUpper
end GroundTheory.Automorphic
