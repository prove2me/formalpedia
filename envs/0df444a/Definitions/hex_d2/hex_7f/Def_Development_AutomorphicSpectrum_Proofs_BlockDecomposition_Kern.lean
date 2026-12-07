-- Prove2me | Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:32.369179+00:00
-- url     : https://prove2.me/theorems/d27fefda-14a5-5cb2-a28e-35ee506910a7
-- title:
--   Kern
-- statement:
--   Definitions and structural lemmas for Kern, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Kern.lean

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
namespace GlobalTheory.CompanionTheory.MajC
def kern (s T₀ : ℝ) (z : ℂ) : ℝ := (‖z‖ ^ 2)⁻¹ * min ((‖z‖ / T₀) ^ s) ((T₀ / ‖z‖) ^ s)
def dt (h : Ad3.K.LC.M22) : ℝ := ‖(Matrix.of h).det‖
def col (h : Ad3.K.LC.M22) : ℝ := max ‖h 0 0‖ ‖h 1 0‖
def hm (ε : ℝ) (N : ℕ) (β : ℝ) (h : Ad3.K.LC.M22) : ℝ :=
  dt h ^ (-(2 + ε)) * col h ^ (-2 + 2 * ε) * ((1 + ‖h‖) ^ N)⁻¹ * ((1 + β * (col h / dt h)) ^ N)⁻¹
def swp (h : Ad3.K.LC.M22) : Ad3.K.LC.M22 := ![h 1, h 0]
def gm (ε β : ℝ) (m : ℕ) (h : Ad3.K.LC.M22) : ℝ :=
  if ‖h 1 0‖ ≤ ‖h 0 0‖ ∧ h 0 0 ≠ 0 then
    β ^ (-ε) * ‖h 0 0‖ ^ (-4 + ε) * ((1 + ‖h 0 0‖) ^ m)⁻¹ * ((1 + ‖h 0 1‖) ^ m)⁻¹ *
      kern ε β (h 1 1 - h 1 0 / h 0 0 * h 0 1)
  else 0
end GlobalTheory.CompanionTheory.MajC


