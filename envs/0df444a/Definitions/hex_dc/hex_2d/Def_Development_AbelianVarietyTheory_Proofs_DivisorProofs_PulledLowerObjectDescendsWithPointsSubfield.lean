-- Prove2me | Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledLowerObjectDescendsWithPointsSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledLowerObjectDescendsWithPointsSubfield
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:48:34.155288+00:00
-- url     : https://prove2.me/theorems/dc2db04d-cc42-5d25-bae8-b3d0d99078c6
-- title:
--   Pulled Lower Object Descends With Points Subfield
-- statement:
--   Definitions and structural lemmas for Pulled Lower Object Descends With Points Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PulledLowerObjectDescendsWithPointsSubfield.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_15.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtalePointOfExt
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackPointDescendsAlgClosedSubfieldStatement
import Definitions.hex_28.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMulEquivPointsOfIsGrpPullback
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UCanon.PtsDescent
end GlobalTheory.UCanon.PtsDescent
namespace GlobalTheory.UCanon.PtsDescent
end GlobalTheory.UCanon.PtsDescent


