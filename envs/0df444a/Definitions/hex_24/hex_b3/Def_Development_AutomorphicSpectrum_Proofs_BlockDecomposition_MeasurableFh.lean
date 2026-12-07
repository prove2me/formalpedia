-- Prove2me | Definitions.hex_24.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableFh
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableFh
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:35.543087+00:00
-- url     : https://prove2.me/theorems/24b33920-2ed3-581f-a8c8-f1cd2db37ab7
-- title:
--   Measurable Fh
-- statement:
--   Definitions and structural lemmas for Measurable Fh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableFh.lean

import Mathlib
import Definitions.hex_de.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableGx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
namespace GlobalTheory.CompanionTheory.PuBndC
def Vw (σ : ℝ) (T : ℂ) : ℝ := ‖T‖ ^ (-2 * σ) * (1 + |Real.log (‖T‖ ^ 2)|) / (1 + ‖T‖ ^ 2) ^ 2
def Bh (σ : ℝ) (h : M22) : ℝ :=
  ‖h 0 0‖ ^ (-2 * σ - 4) * Vw σ ((Matrix.of h).det / h 0 0 ^ 2) / ((1 + ‖h 0 0‖) ^ 3 * (1 + ‖h 0 1‖) ^ 3)
end GlobalTheory.CompanionTheory.PuBndC


