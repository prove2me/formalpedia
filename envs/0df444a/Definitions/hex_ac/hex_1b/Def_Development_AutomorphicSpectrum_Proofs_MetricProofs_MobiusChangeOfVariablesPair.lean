-- Prove2me | Definitions.hex_ac.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusChangeOfVariablesPair
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusChangeOfVariablesPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:22:17.847806+00:00
-- url     : https://prove2.me/theorems/ac1bb2b7-76b3-5947-bc2d-928dbf063f6f
-- title:
--   Mobius Change Of Variables Pair
-- statement:
--   Definitions and structural lemmas for Mobius Change Of Variables Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MobiusChangeOfVariablesPair.lean

import Mathlib
import Definitions.hex_21.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContDiffAtFrameEntry
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq
variable (g : Matrix (Fin 2) (Fin 2) ℂ)
def dom : Set ℂ := {a | den g a ≠ 0}
def cod : Set ℂ := {b | g 1 1 - g 0 1 * b ≠ 0}
variable {g}
end GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq


