-- Prove2me | Definitions.hex_c2.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBaseBlockValueStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBaseBlockValueStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:10:44.781187+00:00
-- url     : https://prove2.me/theorems/c27969bb-c275-53b9-9388-b283978b1f16
-- title:
--   Flag Cover Base Block Value Statement
-- statement:
--   Definitions and structural lemmas for Flag Cover Base Block Value Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverBaseBlockValueStatement.lean

import Mathlib
import Definitions.hex_9c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBaseBlockValue
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoordinateRatioValueAtPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph


