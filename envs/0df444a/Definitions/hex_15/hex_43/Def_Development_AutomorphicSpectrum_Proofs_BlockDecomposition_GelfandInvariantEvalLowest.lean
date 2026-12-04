-- Prove2me | Definitions.hex_15.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantEvalLowest
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantEvalLowest
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:20:37.375479+00:00
-- url     : https://prove2.me/theorems/1543dbba-ac62-5e97-a849-c97d8a6071a5
-- title:
--   Gelfand Invariant Eval Lowest
-- statement:
--   Definitions and structural lemmas for Gelfand Invariant Eval Lowest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandInvariantEvalLowest.lean

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeries
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.EvGel
section Dual
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
def dualFam (E : Fin n → Fin n → Module.End ℂ V) : Fin n → Fin n → Module.End ℂ (Module.Dual ℂ V) :=
  fun a b => (E b a).dualMap
end Dual
end GlobalTheory.CompanionTheory.EvGel


