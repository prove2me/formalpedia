-- Prove2me | Definitions.hex_5e.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OrdLocal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OrdLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:00:32.915181+00:00
-- url     : https://prove2.me/theorems/5ebe5a36-dfb5-57f3-8242-b908ac49cb20
-- title:
--   Ord Local
-- statement:
--   Definitions and structural lemmas for Ord Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/OrdLocal.lean

import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement.OrdinaryLocal
open Polynomial
variable {B : Type} [CommRing B]
end UpperTheory.V.GradeZeroInterpolatingElement.OrdinaryLocal


