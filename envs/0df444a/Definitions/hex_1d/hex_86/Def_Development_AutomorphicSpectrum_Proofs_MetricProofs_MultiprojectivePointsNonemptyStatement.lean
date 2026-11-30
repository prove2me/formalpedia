-- Prove2me | Definitions.hex_1d.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultiprojectivePointsNonemptyStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_MultiprojectivePointsNonemptyStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:51:43.153472+00:00
-- url     : https://prove2.me/theorems/1d869ed4-d8f9-52fe-b747-7e22fcad61a5
-- title:
--   Multiprojective Points Nonempty Statement
-- statement:
--   Definitions and structural lemmas for Multiprojective Points Nonempty Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MultiprojectivePointsNonemptyStatement.lean

import Mathlib
import Definitions.hex_83.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultiprojectivePointsNonempty
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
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


