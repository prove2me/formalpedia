-- Prove2me | Definitions.hex_7f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFibreThetaConstantsRatiosMemSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFibreThetaConstantsRatiosMemSubfield
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T02:22:00.126302+00:00
-- url     : https://prove2.me/theorems/7fb27a6a-f184-5260-bd50-d3243e0a25e3
-- title:
--   Geometric Fibre Theta Constants Ratios Mem Subfield
-- statement:
--   Definitions and structural lemmas for Geometric Fibre Theta Constants Ratios Mem Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricFibreThetaConstantsRatiosMemSubfield.lean

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_18.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtens
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_a1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedThetaConstantsEqScalarMulRootStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
noncomputable section
namespace GlobalTheory.Poinc.Sep.ModelRatio
end GlobalTheory.Poinc.Sep.ModelRatio


