-- Prove2me | Definitions.hex_ec.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaTwoPlacesOverSamePrimeTrivialMeetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaTwoPlacesOverSamePrimeTrivialMeetStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:07:22.69756+00:00
-- url     : https://prove2.me/theorems/ec6b8f33-8da0-56eb-ac52-8bd7847f8b06
-- title:
--   Inertia Two Places Over Same Prime Trivial Meet Statement
-- statement:
--   Definitions and structural lemmas for Inertia Two Places Over Same Prime Trivial Meet Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertiaTwoPlacesOverSamePrimeTrivialMeetStatement.lean

import Mathlib
import Definitions.hex_44.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaTwoPlacesOverSamePrimeTrivialMeet
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial


