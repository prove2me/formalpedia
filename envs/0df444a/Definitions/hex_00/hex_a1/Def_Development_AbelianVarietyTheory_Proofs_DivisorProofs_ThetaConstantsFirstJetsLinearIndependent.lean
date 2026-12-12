-- Prove2me | Definitions.hex_00.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsFirstJetsLinearIndependent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsFirstJetsLinearIndependent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:45:31.851609+00:00
-- url     : https://prove2.me/theorems/00a1e16b-217a-529d-a823-e2ddf4531293
-- title:
--   Theta Constants First Jets Linear Independent
-- statement:
--   Definitions and structural lemmas for Theta Constants First Jets Linear Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsFirstJetsLinearIndependent.lean

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_ba.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanThetaTranslatesTorsionEqTopStatement
import Definitions.hex_9d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLineBundlePowSeparateFirstJetsOriginStatement
import Definitions.hex_63.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSectionValueAbelianPowerStatement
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
open GlobalTheory.UU
noncomputable section
namespace GlobalTheory.MBLow.TRank
end GlobalTheory.MBLow.TRank


