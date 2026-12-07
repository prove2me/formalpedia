-- Prove2me | Definitions.hex_55.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeImageBirationalLinearSystemEqSelfInt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeImageBirationalLinearSystemEqSelfInt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T18:59:14.409831+00:00
-- url     : https://prove2.me/theorems/55a6d6e3-fd02-55fb-854a-f273fdfc02ff
-- title:
--   Degree Image Birational Linear System Eq Self Int
-- statement:
--   Definitions and structural lemmas for Degree Image Birational Linear System Eq Self Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeImageBirationalLinearSystemEqSelfInt.lean

import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_22.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfRingKrullDimConeIdeal
import Definitions.hex_9f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLimsupOfEventuallyPolynomial
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegrality
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_ce.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimConeImageOfBirationalLinearSystemStatement
import Definitions.hex_67.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientPieceFinrankLeH0Statement
import Definitions.hex_b0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLineBundleSectionsLeImageFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open AlgebraicGeometry Filter GlobalTheory.CompHt
open scoped ENNReal
set_option autoImplicit false
namespace GlobalTheory.ImageDegree
end GlobalTheory.ImageDegree


