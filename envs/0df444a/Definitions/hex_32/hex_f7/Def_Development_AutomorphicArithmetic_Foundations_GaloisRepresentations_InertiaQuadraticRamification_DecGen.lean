-- Prove2me | Definitions.hex_32.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_DecGen
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_DecGen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:28:09.652087+00:00
-- url     : https://prove2.me/theorems/32f798ca-2dd6-5b2c-a8bf-ad045daf77c0
-- title:
--   Dec Gen
-- statement:
--   Definitions and structural lemmas for Dec Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/DecGen.lean

import Mathlib
import Definitions.hex_0d.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertSplitAlt
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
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


