-- Prove2me | Definitions.hex_45.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionSwapLineFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionSwapLineFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:38:12.376933+00:00
-- url     : https://prove2.me/theorems/45238d20-9e6a-5752-a510-20ea5fb44319
-- title:
--   Arithmetic Function Swap Line Family
-- statement:
--   Definitions and structural lemmas for Arithmetic Function Swap Line Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFunctionSwapLineFamily.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagCh2EqOfAdjacent
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoGradedDeterminantIsometricStatement
import Definitions.hex_0f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyDivisorDimensionStatement
import Definitions.hex_56.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightPolynomialInDegreesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open GlobalTheory.Cartier GlobalTheory.CovTest.SwapLine
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CovTest.SwapLine
def moveExp (n : Fin 5 → ℤ) : Fin 5 → ℤ := ![0, 0, n 2, n 3 + n 0, n 4 + n 1]
end GlobalTheory.CovTest.SwapLine
end


