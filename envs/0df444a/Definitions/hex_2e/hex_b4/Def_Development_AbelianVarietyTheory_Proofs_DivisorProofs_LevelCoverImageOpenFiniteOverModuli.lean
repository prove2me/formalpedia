-- Prove2me | Definitions.hex_2e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverImageOpenFiniteOverModuli
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverImageOpenFiniteOverModuli
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:52:52.959487+00:00
-- url     : https://prove2.me/theorems/2eb4010b-775a-541e-bbd7-ed278aedf94e
-- title:
--   Level Cover Image Open Finite Over Moduli
-- statement:
--   Definitions and structural lemmas for Level Cover Image Open Finite Over Moduli, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCoverImageOpenFiniteOverModuli.lean

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_7a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveFunctionFieldModelHomOfProjectiveStatement
import Definitions.hex_6a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrCentredPointGenericBothModelsStatement
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeSubsetAbelianLocusOfLevelTraitStatement
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenFiniteOntoOfLevelCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.OpenLev
end GlobalTheory.OpenLev


