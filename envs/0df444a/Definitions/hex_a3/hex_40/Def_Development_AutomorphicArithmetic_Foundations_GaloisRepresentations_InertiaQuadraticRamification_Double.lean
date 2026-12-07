-- Prove2me | Definitions.hex_a3.hex_40.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_Double
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_Double
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:56:58.1954+00:00
-- url     : https://prove2.me/theorems/a340680b-0f2b-5e45-8d6a-34b8a56e5b2d
-- title:
--   Double
-- statement:
--   Definitions and structural lemmas for Double, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/Double.lean

import Mathlib
import Definitions.hex_ff.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ThreeApartOf
import Definitions.hex_bf.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAbelianOverSubfield
import Definitions.hex_33.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalCoreLeFixingSubgroupNormalClosure
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_01.hex_a9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemRealOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published GlobalTheory.RealGal GlobalTheory.UnitaryBC
open scoped Pointwise
namespace UpperTheory.Gal.UnramifiedFromSplittingCriterion
end UpperTheory.Gal.UnramifiedFromSplittingCriterion


