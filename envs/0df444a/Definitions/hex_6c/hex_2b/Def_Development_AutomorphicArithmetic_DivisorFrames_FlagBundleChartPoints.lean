-- Prove2me | Definitions.hex_6c.hex_2b.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagBundleChartPoints
-- name    : Development_AutomorphicArithmetic_DivisorFrames_FlagBundleChartPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:31:31.608365+00:00
-- url     : https://prove2.me/theorems/6c2ba1e1-d081-565a-be97-e8a635927d74
-- title:
--   Flag Bundle Chart Points
-- statement:
--   Definitions and structural lemmas for Flag Bundle Chart Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FlagBundleChartPoints.lean

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_f0.hex_4b.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsAdaptedFlagCharts
import Definitions.hex_ee.hex_bc.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagChartTransitionTriangular
import Definitions.hex_cb.hex_1f.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagConnectionAdapted
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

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
section SlopeTestRemainingChoices
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (appLinear appLinear_apply)
end SlopeTestRemainingChoices


