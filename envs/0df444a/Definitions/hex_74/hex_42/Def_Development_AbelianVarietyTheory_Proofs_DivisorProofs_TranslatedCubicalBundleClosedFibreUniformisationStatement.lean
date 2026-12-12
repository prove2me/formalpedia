-- Prove2me | Definitions.hex_74.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatedCubicalBundleClosedFibreUniformisationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatedCubicalBundleClosedFibreUniformisationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:19:23.930766+00:00
-- url     : https://prove2.me/theorems/744262de-571e-5da7-b581-13c97165662a
-- title:
--   Translated Cubical Bundle Closed Fibre Uniformisation Statement
-- statement:
--   Definitions and structural lemmas for Translated Cubical Bundle Closed Fibre Uniformisation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslatedCubicalBundleClosedFibreUniformisationStatement.lean

import Mathlib
import Definitions.hex_6d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatedCubicalBundleClosedFibreUniformisation
import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveCubeBaseChange
import Definitions.hex_b5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreUniformisationDataIsEvenCubicalOnClosedFibre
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


