-- Prove2me | Definitions.hex_44.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaTwoPlacesOverSamePrimeTrivialMeet
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaTwoPlacesOverSamePrimeTrivialMeet
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T23:03:22.049191+00:00
-- url     : https://prove2.me/theorems/44066315-46a8-5ae6-85a8-04d2c45d30ed
-- title:
--   Inertia Two Places Over Same Prime Trivial Meet
-- statement:
--   Definitions and structural lemmas for Inertia Two Places Over Same Prime Trivial Meet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertiaTwoPlacesOverSamePrimeTrivialMeet.lean

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ff.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaDecompositionFactStatement
import Definitions.hex_86.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegerDeepAtOnePlaceUnitAtOtherStatement
import Definitions.hex_27.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaFixedIntegralOfSeparatingElementStatement
import Definitions.hex_f1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaFixedRootsPerturbedPolynomialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.InertiaTwoPlaces
open Polynomial
end GlobalTheory.InertiaTwoPlaces


