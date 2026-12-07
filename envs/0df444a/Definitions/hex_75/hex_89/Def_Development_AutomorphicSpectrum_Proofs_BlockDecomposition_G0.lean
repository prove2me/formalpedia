-- Prove2me | Definitions.hex_75.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G0
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G0
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:52.499382+00:00
-- url     : https://prove2.me/theorems/758989c6-00c1-5a57-a615-19c791a343cd
-- title:
--   G0
-- statement:
--   Definitions and structural lemmas for G0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/G0.lean

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Ad3 Ad3.LR Ad3.LR.C
namespace GlobalTheory.CompanionTheory.PuBnd
def Wt (N : ℕ) (h : M22) (x : Fin 2 → ℝ) : ℝ :=
  1 / (1 + ‖h‖ + |h 0 0 * x 0 + h 0 1 * x 1| + |h 1 0 * x 0 + h 1 1 * x 1|) ^ N
def Ew (k : ℕ) (D R : ℝ) : ℝ :=
  (|D| / R) ^ ((2 * (k : ℝ) - 1) / 2) * Real.exp (-(2 * Real.pi * |D| / R))
def V (k : ℕ) (σ T : ℝ) : ℝ := |T| ^ ((k : ℝ) - 1 - σ) * Real.exp (-(Real.pi * |T|))
def G0 (k : ℕ) (σ a b c d : ℝ) : ℝ :=
  |a| ^ (-2 - σ) / ((1 + |a|) ^ 2 * (1 + |b|) ^ 2) * V k σ ((d - c * b / a) / a)
def Gi (k : ℕ) (σ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if |q.2.1| ≤ |q.1.1| then G0 k σ q.1.1 q.1.2 q.2.1 q.2.2 else 0
end GlobalTheory.CompanionTheory.PuBnd


