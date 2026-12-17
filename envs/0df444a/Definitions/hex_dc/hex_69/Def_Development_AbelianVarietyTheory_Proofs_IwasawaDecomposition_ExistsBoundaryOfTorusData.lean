-- Prove2me | Definitions.hex_dc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundaryOfTorusData
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundaryOfTorusData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:52:32.188842+00:00
-- url     : https://prove2.me/theorems/dc69a808-c3c7-5301-a967-0c37ad93aadd
-- title:
--   Exists Boundary Of Torus Data
-- statement:
--   Definitions and structural lemmas for Exists Boundary Of Torus Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundaryOfTorusData.lean

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPositiveHermitianFormDomainStatement
import Definitions.hex_0d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KaehlerPotentialComparisonDomainStatement
import Definitions.hex_ee.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricPullbackGramAndInvarianceStatement
import Definitions.hex_1f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricsSmoothStatement
import Definitions.hex_9e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeNormSmoothStatement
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


