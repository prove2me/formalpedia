-- Prove2me | Definitions.hex_9c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSectionValueTangentEqAdicExpansionSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSectionValueTangentEqAdicExpansionSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T18:58:52.459871+00:00
-- url     : https://prove2.me/theorems/9c2f73a9-c7f6-54fa-9923-1eac739cd2bc
-- title:
--   Integral Section Value Tangent Eq Adic Expansion Sum
-- statement:
--   Definitions and structural lemmas for Integral Section Value Tangent Eq Adic Expansion Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSectionValueTangentEqAdicExpansionSum.lean

import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_a7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigValD
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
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
namespace GlobalTheory.MBLow.TanExp
open IsLocalRing GlobalTheory.FormalValue
end GlobalTheory.MBLow.TanExp
end


