-- Prove2me | Definitions.hex_af.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatedUniformisationBundleEvenClosedFibreTor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatedUniformisationBundleEvenClosedFibreTor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:24:14.141758+00:00
-- url     : https://prove2.me/theorems/af044f25-060c-5e29-b3f1-799afdbeef0c
-- title:
--   Translated Uniformisation Bundle Even Closed Fibre Tor
-- statement:
--   Definitions and structural lemmas for Translated Uniformisation Bundle Even Closed Fibre Tor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslatedUniformisationBundleEvenClosedFibreTor.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveCubeBaseChange
import Definitions.hex_b5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreUniformisationDataIsEvenCubicalOnClosedFibre
import Definitions.hex_5e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalTrivTranslateOrderTwoStatement
import Definitions.hex_74.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatedCubicalBundleClosedFibreUniformisationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.TransEven
open GlobalTheory.UU
end GlobalTheory.Mum.TransEven


