-- Prove2me | Definitions.hex_b1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtBasePoint
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtBasePoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:06:46.455064+00:00
-- url     : https://prove2.me/theorems/b17a9ccf-cd89-56ed-b342-e6200dabfa26
-- title:
--   Flag Cover Frames At Base Point
-- statement:
--   Definitions and structural lemmas for Flag Cover Frames At Base Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverFramesAtBasePoint.lean

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_39.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointRegularStatement
import Definitions.hex_66.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorOfRegularMatrixValueStatement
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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.CovGraph
end GlobalTheory.CompanionTheory.Ar.PB.CovGraph


