-- Prove2me | Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveMixedHeightReciprocityTwoSections
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveMixedHeightReciprocityTwoSections
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:56:49.348273+00:00
-- url     : https://prove2.me/theorems/1568c9bf-d2d3-5a03-89b0-e621cfb2293c
-- title:
--   Inductive Mixed Height Reciprocity Two Sections
-- statement:
--   Definitions and structural lemmas for Inductive Mixed Height Reciprocity Two Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InductiveMixedHeightReciprocityTwoSections.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_47.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedWeilDivisorSumSymmNoCommonDivisorStatement
import Definitions.hex_64.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightOneIffPointClosureDimProjArithStatement
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjArithAmbientVerticalOrArithmeticVarietyStatement
import Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchRestrictedEqZeroOfNoComplexPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
namespace GlobalTheory.MixHt
set_option autoImplicit false
end GlobalTheory.MixHt
namespace GlobalTheory.MixHt
end GlobalTheory.MixHt


