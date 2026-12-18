-- Prove2me | Definitions.hex_ba.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleRegularBaseFirst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleRegularBaseFirst
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:53:41.678513+00:00
-- url     : https://prove2.me/theorems/ba7d0c68-7c1b-507b-bb34-e3fef33fb895
-- title:
--   Flag Bundle Regular Base First
-- statement:
--   Definitions and structural lemmas for Flag Bundle Regular Base First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleRegularBaseFirst.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernFormSecondChernClass
import Definitions.hex_5a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDescendsFromGenericFibre
import Definitions.hex_0a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSmoothRelativeDimensionStatement
import Definitions.hex_20.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchIntersectionCombinationLogNormStatement
import Definitions.hex_3b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFirstStatement
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullSecondStatement
import Definitions.hex_39.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSumSmul
import Definitions.hex_16.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEvalFormModRelationEqStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_6c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFunctionalChernIntegralStatement
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BlockPoint.EvenPow
section Algebra
open MvPolynomial GlobalTheory.LineForm
def coefE (i : ℕ) (R : MvPolynomial (Fin 3) ℝ) (j : ℕ) : MvPolynomial (Fin 3) ℝ :=
  C ((-4) ^ j * (i.choose j : ℝ)) * (X 1 + X 2) ^ (2 * (i - j)) * rename (![1, 2, 0] : Fin 3 → Fin 3) R
end Algebra
section Main
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open GlobalTheory.Cartier GlobalTheory.CovTest.SwapLine
open scoped Classical
end Main
end GlobalTheory.BlockPoint.EvenPow


