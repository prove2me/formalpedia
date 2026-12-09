-- Prove2me | Definitions.hex_0f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateSectionValuesBoundedIntegralTangent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateSectionValuesBoundedIntegralTangent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T20:48:12.11333+00:00
-- url     : https://prove2.me/theorems/0f143ede-85a9-57b1-83d1-348ca9aff6e8
-- title:
--   Translate Section Values Bounded Integral Tangent
-- statement:
--   Definitions and structural lemmas for Translate Section Values Bounded Integral Tangent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateSectionValuesBoundedIntegralTangent.lean

import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_23.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrVal
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilySectionSpanPullbacksUnitBallStatement
import Definitions.hex_9f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberSectionValueLinearCombinationStatement
import Definitions.hex_e3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackSectionIntegralValueDualPointStatement
import Definitions.hex_db.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatedDualPointOfIntegralTorusExtPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.MBLow
end GlobalTheory.MBLow
end


