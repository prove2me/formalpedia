-- Prove2me | Definitions.hex_2a.hex_62.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorMetric
-- name    : Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorMetric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:31:44.011117+00:00
-- url     : https://prove2.me/theorems/2a6291e0-a06b-5e8b-a950-6feb6f9e1e00
-- title:
--   True Model Chart Divisor Metric
-- statement:
--   Definitions and structural lemmas for True Model Chart Divisor Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TrueModelChartDivisorMetric.lean

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_f0.hex_4b.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsAdaptedFlagCharts
import Definitions.hex_41.hex_be.Def_Development_AutomorphicArithmetic_DivisorFrames_ChartFrameDivisor
import Definitions.hex_e6.hex_a5.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagLineMetricExpBound
import Definitions.hex_45.hex_9f.Def_Development_AutomorphicArithmetic_DivisorFrames_GrSqTransposeInverse
import Definitions.hex_1e.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.VB GlobalTheory.TangentOrigin GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.BcLie GlobalTheory.CovTest GlobalTheory.Mean4O GlobalTheory.Cartier GlobalTheory.TrueCx
open scoped ComplexOrder


