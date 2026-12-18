-- Prove2me | Definitions.hex_38.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_DerAdjoin
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_DerAdjoin
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T11:32:15.907557+00:00
-- url     : https://prove2.me/theorems/383141bb-55b6-5d10-bb13-128f6e5bec4e
-- title:
--   Der Adjoin
-- statement:
--   Definitions and structural lemmas for Der Adjoin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/DerAdjoin.lean

import Definitions.hex_41.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdinaryHeckeAlgebraIntegral
import Definitions.hex_9b.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_TpSingle
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.Th
namespace UpperTheory.V.Th.EtaleDerivations
open IsLocalRing Polynomial
variable {O B X : Type} [CommRing O] [CommRing B] [Algebra O B] [AddCommGroup X] [Module O X]
end UpperTheory.V.Th.EtaleDerivations


