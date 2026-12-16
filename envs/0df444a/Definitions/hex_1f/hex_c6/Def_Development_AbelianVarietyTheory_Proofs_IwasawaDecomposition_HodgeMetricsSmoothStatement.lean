-- Prove2me | Definitions.hex_1f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricsSmoothStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricsSmoothStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:14:35.938977+00:00
-- url     : https://prove2.me/theorems/1fc61969-48aa-55e1-a879-88101caee744
-- title:
--   Hodge Metrics Smooth Statement
-- statement:
--   Definitions and structural lemmas for Hodge Metrics Smooth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricsSmoothStatement.lean

import Mathlib
import Definitions.hex_3b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricsSmooth
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff


