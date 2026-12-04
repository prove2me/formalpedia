-- Prove2me | Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:29:57.177665+00:00
-- url     : https://prove2.me/theorems/962aeba0-4403-559b-8ce4-bf16f3793b28
-- title:
--   Degree One Automorphism Lift
-- statement:
--   Definitions and structural lemmas for Degree One Automorphism Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DegreeOneAutomorphismLift.lean

import Mathlib
import Definitions.hex_88.hex_f3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open Polynomial NumberField IsDedekindDomain IsLocalRing
section Generic
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (f : R →+* S)
end Generic
section NumberField
variable {L : Type*} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))
end NumberField
end GroundTheory.Global


