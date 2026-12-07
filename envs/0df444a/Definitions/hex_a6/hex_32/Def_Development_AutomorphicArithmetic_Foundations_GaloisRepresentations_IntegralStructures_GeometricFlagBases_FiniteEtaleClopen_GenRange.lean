-- Prove2me | Definitions.hex_a6.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_GenRange
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_GenRange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:38:37.850004+00:00
-- url     : https://prove2.me/theorems/a632ba43-d415-51b6-acc7-997747246d11
-- title:
--   Gen Range
-- statement:
--   Definitions and structural lemmas for Gen Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/FiniteEtaleClopen/GenRange.lean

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


