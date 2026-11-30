-- Prove2me | Definitions.hex_5c.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnUncurryOfFrame
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnUncurryOfFrame
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:07:39.551625+00:00
-- url     : https://prove2.me/theorems/5c7e6856-1c2c-5f26-896a-e86b939d8bac
-- title:
--   Cont Diff On Uncurry Of Frame
-- statement:
--   Definitions and structural lemmas for Cont Diff On Uncurry Of Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffOnUncurryOfFrame.lean

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
namespace GlobalTheory.CompanionTheory.WaveCp.Frame
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def eps (p : Bool × Fin n × Fin n) (A : Mat n) : ℝ :=
  if p.1 then (A p.2.1 p.2.2).re else (A p.2.1 p.2.2).im
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end GlobalTheory.CompanionTheory.WaveCp.Frame


