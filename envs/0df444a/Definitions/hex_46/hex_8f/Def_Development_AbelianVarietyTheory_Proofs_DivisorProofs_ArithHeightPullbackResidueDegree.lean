-- Prove2me | Definitions.hex_46.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightPullbackResidueDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightPullbackResidueDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:56:21.632907+00:00
-- url     : https://prove2.me/theorems/468f9815-6f89-5b3a-bb60-4f2ea79d6601
-- title:
--   Arith Height Pullback Residue Degree
-- statement:
--   Definitions and structural lemmas for Arith Height Pullback Residue Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHeightPullbackResidueDegree.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_f1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPointClosureDimBasicProjArithAmbientStatement
import Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointClosureDimLeAndResidueDegreeNeZeroIffStatement
import Definitions.hex_3e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominantRestrictionPointClosuresStatement
import Definitions.hex_b2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyPullbackStructureModuleIso
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberZeroSmallImage
import Definitions.hex_e3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeProjOverModL
import Definitions.hex_11.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtaleFiniteFreeNbhd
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ProjFormulaVert
end GlobalTheory.ProjFormulaVert
namespace GlobalTheory.ProjFormulaVert
end GlobalTheory.ProjFormulaVert


