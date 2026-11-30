-- Prove2me | Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:13:45.058815+00:00
-- url     : https://prove2.me/theorems/89b223e3-a6cb-4f2d-b575-44171c0dc3de
-- title:
--   Psum Smul
-- statement:
--   Definitions and structural lemmas for Psum Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
namespace GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}
def psum (r : ι → Fin N → ℝ) (τ : ι) (m : ℕ) : ℝ := ∑ k ∈ (univ : Finset (Fin N)).filter (fun k : Fin N => k.val < m), r τ k
def DegData (j : ℕ) (q : ℝ) (r : ι → Fin N → ℝ) : Prop :=
  ∃ P e : ℝ, 0 ≤ P ∧ (q - 2) * P ≤ e ∧ (∀ τ (m : ℕ), 1 ≤ m → m < N → psum r τ m ≤ P) ∧
    (∀ τ, psum r τ N = 0) ∧ -2 * ∑ τ, psum r τ j = e
def ext (v : Fin N → ℝ) (k : ℕ) : ℝ := if h : k < N then v ⟨k, h⟩ else 0
end GlobalTheory.PowerSumSmul


