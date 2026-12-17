-- Prove2me | Definitions.hex_d2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogChartLinearIndependentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogChartLinearIndependentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:23:47.030321+00:00
-- url     : https://prove2.me/theorems/d2658b0e-326d-5d0c-a9ef-53a819efe94e
-- title:
--   Log Chart Linear Independent Statement
-- statement:
--   Definitions and structural lemmas for Log Chart Linear Independent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogChartLinearIndependentStatement.lean

import Mathlib
import Definitions.hex_87.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogChartLinearIndependent
import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder


