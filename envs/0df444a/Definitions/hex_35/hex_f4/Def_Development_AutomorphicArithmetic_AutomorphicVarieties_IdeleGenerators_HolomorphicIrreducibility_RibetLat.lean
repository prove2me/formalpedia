-- Prove2me | Definitions.hex_35.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_RibetLat
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_RibetLat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T12:17:29.81239+00:00
-- url     : https://prove2.me/theorems/35f455d6-5afc-5456-8b25-a774d336113c
-- title:
--   Ribet Lat
-- statement:
--   Definitions and structural lemmas for Ribet Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/RibetLat.lean

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_f3.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial UpperTheory.V.Af
open scoped Matrix
namespace UpperTheory.V.Sd
section
variable {k : Type} [NormedField k] [IsUltrametricDist k]
end
end UpperTheory.V.Sd


