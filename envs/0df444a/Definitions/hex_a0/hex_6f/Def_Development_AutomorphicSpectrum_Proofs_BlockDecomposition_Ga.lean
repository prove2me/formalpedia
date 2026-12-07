-- Prove2me | Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:07:48.141863+00:00
-- url     : https://prove2.me/theorems/a06f3cdf-454a-5267-9a6f-b0a55b0e40bc
-- title:
--   Ga
-- statement:
--   Definitions and structural lemmas for Ga, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Ga.lean

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.K.LC
namespace GlobalTheory.CompanionTheory.PerUC
def rr (h : M22) : ℝ := ‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2
def yb (h : M22) : ℝ := GlobalTheory.CompanionTheory.MajC.dt h ^ 2 / rr h ^ 2
def gx (σ : ℝ) (N : ℕ) (h : M22) : ℝ :=
  (GlobalTheory.CompanionTheory.MajC.dt h ^ 3)⁻¹ * (yb h ^ ((1 : ℝ) / 2) * (1 + |Real.log (yb h)|) / (1 + yb h) ^ N) *
    (GlobalTheory.CompanionTheory.MajC.col h / GlobalTheory.CompanionTheory.MajC.dt h) ^ (2 * σ - 2) / (1 + ‖h‖) ^ N
def ga (σ : ℝ) (m : ℕ) (h : M22) : ℝ :=
  if ‖h 1 0‖ ≤ ‖h 0 0‖ ∧ h 0 0 ≠ 0 then
    ‖h 0 0‖ ^ (-2 - 2 * σ) * ((1 + ‖h 0 0‖) ^ m)⁻¹ * ((1 + ‖h 0 1‖) ^ m)⁻¹ *
      GlobalTheory.CompanionTheory.MajC.kern (1 - σ) ‖h 0 0‖ (h 1 1 - h 1 0 / h 0 0 * h 0 1)
  else 0
end GlobalTheory.CompanionTheory.PerUC


