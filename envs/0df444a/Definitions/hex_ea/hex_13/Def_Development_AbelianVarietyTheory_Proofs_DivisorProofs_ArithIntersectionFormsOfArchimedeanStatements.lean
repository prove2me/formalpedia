-- Prove2me | Definitions.hex_ea.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormsOfArchimedeanStatements
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormsOfArchimedeanStatements
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T15:51:23.877517+00:00
-- url     : https://prove2.me/theorems/ea130704-7d78-596e-bcbd-0c19acef2c06
-- title:
--   Arith Intersection Forms Of Archimedean Statements
-- statement:
--   Definitions and structural lemmas for Arith Intersection Forms Of Archimedean Statements, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithIntersectionFormsOfArchimedeanStatements.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_3e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedHeightOfArchimedeanIntegralsStatement
import Definitions.hex_d2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionNumberExistsOfMixedHeightsStatement
import Definitions.hex_bf.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithHeightEqMixedHeightDiagonalStatement
import Definitions.hex_4e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithMixedInterInductiveOfMixedHeightsStatement
import Definitions.hex_07.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightProjectionFormulaEveryPointStatement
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
namespace GlobalTheory.MixHtCalc
end GlobalTheory.MixHtCalc


