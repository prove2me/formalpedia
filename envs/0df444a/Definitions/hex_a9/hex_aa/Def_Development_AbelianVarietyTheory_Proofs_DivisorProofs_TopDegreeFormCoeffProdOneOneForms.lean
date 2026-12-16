-- Prove2me | Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeFormCoeffProdOneOneForms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeFormCoeffProdOneOneForms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:27:45.706485+00:00
-- url     : https://prove2.me/theorems/a9aa17d6-2224-5c1f-b28e-3d42f75521d3
-- title:
--   Top Degree Form Coeff Prod One One Forms
-- statement:
--   Definitions and structural lemmas for Top Degree Form Coeff Prod One One Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeFormCoeffProdOneOneForms.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GoodTop
open GlobalTheory.GoodMetric.LinSubst
end GlobalTheory.GoodTop


