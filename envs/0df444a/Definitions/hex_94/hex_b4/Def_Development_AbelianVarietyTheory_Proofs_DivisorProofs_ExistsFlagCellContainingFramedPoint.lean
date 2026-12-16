-- Prove2me | Definitions.hex_94.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagCellContainingFramedPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagCellContainingFramedPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:44:15.971299+00:00
-- url     : https://prove2.me/theorems/94b4bdee-6577-5f1a-bb60-adad0d42fc48
-- title:
--   Exists Flag Cell Containing Framed Point
-- statement:
--   Definitions and structural lemmas for Exists Flag Cell Containing Framed Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagCellContainingFramedPoint.lean

import Mathlib
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellFramesLastStepEigenmodulesStatement
import Definitions.hex_3a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnitriangularMulUpperTriangularOfIsUnitLeadStatement
import Definitions.hex_c3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRowPermLeadingMinorsNotMemStatement
import Definitions.hex_42.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenIsUnitOfNotMemMapStatement
import Definitions.hex_6b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenNbhdPointMemOpenStatement
import Definitions.hex_eb.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameVectorsEqEigenFrameMulInvertibleStatement
import Definitions.hex_51.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellPointImageAndFrameStatement
import Definitions.hex_38.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriesFramedPointOfUnitTriangularChartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagMod.FieldFlag
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
open MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
end GlobalTheory.FlagMod.FieldFlag


