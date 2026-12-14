-- Prove2me | Definitions.hex_b1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueUnitUniformisedOfAbsValueOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueUnitUniformisedOfAbsValueOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:01:03.706249+00:00
-- url     : https://prove2.me/theorems/b11e39e0-5703-5638-be9a-163c055de2df
-- title:
--   Key Value Unit Uniformised Of Abs Value One
-- statement:
--   Definitions and structural lemmas for Key Value Unit Uniformised Of Abs Value One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueUnitUniformisedOfAbsValueOne.lean

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_33.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNonzeroFibresUnitMultipleThetaSeriesStatement
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteAlgClosedFieldDvrEmbeddingStatement
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfNormOneFractionRingDvrStatement
import Definitions.hex_bf.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSectionExpandsIntegrallyGenericFibreStatement
import Definitions.hex_3c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataValuesUltrametricStatement
import Definitions.hex_bd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HvHolds
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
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
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.KeyEven
end GlobalTheory.KeyEven


