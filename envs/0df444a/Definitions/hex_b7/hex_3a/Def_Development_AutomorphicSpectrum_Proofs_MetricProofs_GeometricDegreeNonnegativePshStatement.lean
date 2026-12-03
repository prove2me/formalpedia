-- Prove2me | Definitions.hex_b7.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GeometricDegreeNonnegativePshStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_GeometricDegreeNonnegativePshStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T23:46:06.981588+00:00
-- url     : https://prove2.me/theorems/b73a6c8e-a4e1-5cbf-b4ef-7fe8be4aee70
-- title:
--   Geometric Degree Nonnegative Psh Statement
-- statement:
--   Definitions and structural lemmas for Geometric Degree Nonnegative Psh Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GeometricDegreeNonnegativePshStatement.lean

import Mathlib
import Definitions.hex_7e.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GeometricDegreeNonnegativePsh
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree


