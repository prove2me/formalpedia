-- Prove2me | Definitions.hex_2e.hex_40.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_TwoPrimes
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_TwoPrimes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:45.618824+00:00
-- url     : https://prove2.me/theorems/2e407f50-318b-55c1-b10e-5ce8ec07e661
-- title:
--   Two Primes
-- statement:
--   Definitions and structural lemmas for Two Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/TwoPrimes.lean

import Mathlib
import Definitions.hex_0d.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertSplitAlt
import Definitions.hex_a6.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published GlobalTheory.RealGal GlobalTheory.UnitaryBC
open UpperTheory.Gal.UnramifiedFromSplittingCriterion


