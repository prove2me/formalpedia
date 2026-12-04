-- Prove2me | Definitions.hex_0c.hex_64.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PFnRing
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PFnRing
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T22:32:52.089439+00:00
-- url     : https://prove2.me/theorems/0c6455d1-65d5-507d-a3f8-82e561964432
-- title:
--   PFn Ring
-- statement:
--   Definitions and structural lemmas for PFn Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PFnRing.lean

import Definitions.hex_f5.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_IsAdmissibleIntegralBasisChangeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.G3
namespace UpperTheory.Gal.G3.FunctionRings
variable {G R : Type} [Group G] [Field R] {K : Subgroup G}
variable {B : Scheme.{0}} (X : Tower B G)
end UpperTheory.Gal.G3.FunctionRings


