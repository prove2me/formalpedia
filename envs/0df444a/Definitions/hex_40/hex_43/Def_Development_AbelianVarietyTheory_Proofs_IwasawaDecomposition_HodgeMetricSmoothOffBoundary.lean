-- Prove2me | Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:23:36.421561+00:00
-- url     : https://prove2.me/theorems/4043c837-2616-5225-86c1-ff37bd5c9490
-- title:
--   Hodge Metric Smooth Off Boundary
-- statement:
--   Definitions and structural lemmas for Hodge Metric Smooth Off Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricSmoothOffBoundary.lean

import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_4e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricOnSetStatement
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeSmoothConjStatement
import Definitions.hex_9f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGramNearPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false


