-- Prove2me | Definitions.hex_4c.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUR
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUR
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:42.048195+00:00
-- url     : https://prove2.me/theorems/4c73b8e1-e971-5c12-bfac-2cf8d5ef3e13
-- title:
--   Measurable UR
-- statement:
--   Definitions and structural lemmas for Measurable UR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUR.lean

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex
open Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst
namespace GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push
def uR (ε : Bool) (θ : ℝ) : Fin 2 → ℝ := ![-Real.sin θ, if ε then -Real.cos θ else Real.cos θ]
def sgE (ε : Bool) : ℝ := if ε then -1 else 1
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push
end


