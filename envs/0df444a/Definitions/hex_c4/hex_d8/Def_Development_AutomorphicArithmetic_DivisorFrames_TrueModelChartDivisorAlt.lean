-- Prove2me | Definitions.hex_c4.hex_d8.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorAlt
-- name    : Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:00:40.677789+00:00
-- url     : https://prove2.me/theorems/c4d875dd-9b78-5aab-a117-1471be734f91
-- title:
--   True Model Chart Divisor Alt
-- statement:
--   Definitions and structural lemmas for True Model Chart Divisor Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TrueModelChartDivisorAlt.lean

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_f0.hex_4b.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsAdaptedFlagCharts
import Definitions.hex_41.hex_be.Def_Development_AutomorphicArithmetic_DivisorFrames_ChartFrameDivisor
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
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


