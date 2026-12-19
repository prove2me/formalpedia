-- Prove2me | Definitions.hex_3f.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_GoodDelta
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_GoodDelta
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T03:39:16.457757+00:00
-- url     : https://prove2.me/theorems/3fefb5fc-7ba5-5bd4-bcd5-4217273e0a92
-- title:
--   Good Delta
-- statement:
--   Definitions and structural lemmas for Good Delta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/GoodDelta.lean

import Mathlib
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FrobeniusTwistedHilbertNinetyAlt
import Definitions.hex_ca.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_NormPoly
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.DZA GlobalTheory.LBC
open scoped Classical
namespace UpperTheory.Gal.InertialTypesAlt.L
section Alg
variable {n : ℕ}
end Alg
section Int
variable {K : Type} [Field K] [ValuativeRel K]
end Int
end UpperTheory.Gal.InertialTypesAlt.L


