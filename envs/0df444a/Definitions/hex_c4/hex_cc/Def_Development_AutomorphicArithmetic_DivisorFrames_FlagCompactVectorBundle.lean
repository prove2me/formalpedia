-- Prove2me | Definitions.hex_c4.hex_cc.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCompactVectorBundle
-- name    : Development_AutomorphicArithmetic_DivisorFrames_FlagCompactVectorBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:30.233566+00:00
-- url     : https://prove2.me/theorems/c4ccd193-cea6-5bb4-a541-b92210441c87
-- title:
--   Flag Compact Vector Bundle
-- statement:
--   Definitions and structural lemmas for Flag Compact Vector Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FlagCompactVectorBundle.lean

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_58.hex_bc.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsChartTransition
import Definitions.hex_a9.hex_b9.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsFlagOfTriangularCharts
import Definitions.hex_ee.hex_bc.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagChartTransitionTriangular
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


