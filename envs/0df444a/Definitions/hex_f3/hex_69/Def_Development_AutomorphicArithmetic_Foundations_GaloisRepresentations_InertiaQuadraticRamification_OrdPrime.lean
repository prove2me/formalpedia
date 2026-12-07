-- Prove2me | Definitions.hex_f3.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_OrdPrime
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_OrdPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:56:49.321489+00:00
-- url     : https://prove2.me/theorems/f3690529-6206-5b23-8115-ad11fc8317ec
-- title:
--   Ord Prime
-- statement:
--   Definitions and structural lemmas for Ord Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/OrdPrime.lean

import Mathlib
import Definitions.hex_28.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_UnrCharAtOf
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_ec.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOpenNormalFiniteIndexLeAbsGaloisGroup
import Definitions.hex_09.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOpenNormalFiniteIndexLeAbsGaloisGroupStatement
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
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
open scoped Pointwise


