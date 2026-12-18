-- Prove2me | Definitions.hex_24.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleMapOfSameUniformisedCoords
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleMapOfSameUniformisedCoords
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:46:07.249495+00:00
-- url     : https://prove2.me/theorems/2417e57f-b682-584d-b387-a701a21ba5c0
-- title:
--   Exists Triple Map Of Same Uniformised Coords
-- statement:
--   Definitions and structural lemmas for Exists Triple Map Of Same Uniformised Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTripleMapOfSameUniformisedCoords.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_a1.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnBasicOpenOfComesFromBaseStatement
import Definitions.hex_50.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUniformisationPullbackLocalMapStatement
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromBaseStableUnderPullbackOfDataStatement
import Definitions.hex_04.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegIdSameCoordinatesStatement
import Definitions.hex_d9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleIsoOfLinearDegenerationDataIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


