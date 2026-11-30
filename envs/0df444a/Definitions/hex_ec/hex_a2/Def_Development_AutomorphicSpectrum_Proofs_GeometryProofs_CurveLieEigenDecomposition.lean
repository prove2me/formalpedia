-- Prove2me | Definitions.hex_ec.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLieEigenDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLieEigenDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:06:20.792212+00:00
-- url     : https://prove2.me/theorems/eca2c74e-6ae7-58ce-9afb-a8076b7d4cd1
-- title:
--   Curve Lie Eigen Decomposition
-- statement:
--   Definitions and structural lemmas for Curve Lie Eigen Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CurveLieEigenDecomposition.lean

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_1d.hex_80.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiEigVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
namespace GlobalTheory.CompanionTheory.Ar.EigVal
end GlobalTheory.CompanionTheory.Ar.EigVal


