-- Prove2me | Definitions.hex_b9.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_CoverCut
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_CoverCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:38:45.252297+00:00
-- url     : https://prove2.me/theorems/b9b8c273-4a0f-5180-84a7-15a327245e28
-- title:
--   Cover Cut
-- statement:
--   Definitions and structural lemmas for Cover Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/FiniteEtaleClopen/CoverCut.lean

import Definitions.hex_36.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_ClopenExtAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open GlobalTheory.GalV (HTower)
open UpperTheory.Gal.Int.Geo UpperTheory.Gal.Int.Geo.Cut
namespace UpperTheory.Gal.Int.Geo.Cut
open GlobalTheory.GalV (Splits)
end UpperTheory.Gal.Int.Geo.Cut


