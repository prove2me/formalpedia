-- Prove2me | Definitions.hex_dc.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_AllUnr
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_AllUnr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:56:17.028472+00:00
-- url     : https://prove2.me/theorems/dcef9036-0b7a-5966-8b96-4edd21ae02f6
-- title:
--   All Unr
-- statement:
--   Definitions and structural lemmas for All Unr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/AllUnr.lean

import Mathlib
import Definitions.hex_ff.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ThreeApartOf
import Definitions.hex_09.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticNormHeckeCharRamifiedBelowRamifiedPrime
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


