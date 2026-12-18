-- Prove2me | Definitions.hex_98.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitFiniteExtensionClassicalPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitFiniteExtensionClassicalPoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:39:40.69578+00:00
-- url     : https://prove2.me/theorems/98606623-01d0-548a-aced-ef8e0f65b9f1
-- title:
--   Exists Unitary Trait Finite Extension Classical Point
-- statement:
--   Definitions and structural lemmas for Exists Unitary Trait Finite Extension Classical Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryTraitFiniteExtensionClassicalPoint.lean

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitThroughModuliGenericPoint
import Definitions.hex_53.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitsOfModuliPointHaveIsomorphicProportionalLat
import Definitions.hex_c8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBallEqOfIntegralDvr
import Definitions.hex_8d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicMemRangeCompleteDvrPadicAlgCl
import Definitions.hex_07.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionCompleteDvrPadicAlgCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UTraitExtLab
end GlobalTheory.UTraitExtLab


