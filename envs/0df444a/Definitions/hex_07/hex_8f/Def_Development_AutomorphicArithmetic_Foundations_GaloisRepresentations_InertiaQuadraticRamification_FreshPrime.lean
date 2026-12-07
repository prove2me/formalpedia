-- Prove2me | Definitions.hex_07.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_FreshPrime
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_FreshPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:28:06.264487+00:00
-- url     : https://prove2.me/theorems/078f3592-fba7-5a93-9cc2-0c6d4ed82600
-- title:
--   Fresh Prime
-- statement:
--   Definitions and structural lemmas for Fresh Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/FreshPrime.lean

import Mathlib
import Definitions.hex_b7.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertiaGenAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory.Gal.UnramifiedFromSplittingCriterion


