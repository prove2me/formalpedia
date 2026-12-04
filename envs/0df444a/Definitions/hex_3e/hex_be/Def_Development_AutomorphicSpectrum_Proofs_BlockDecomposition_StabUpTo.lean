-- Prove2me | Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:50.569317+00:00
-- url     : https://prove2.me/theorems/3ebe74e6-1309-51b0-b884-6adc13687ade
-- title:
--   Stab Up To
-- statement:
--   Definitions and structural lemmas for Stab Up To, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabUpTo.lean

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.CompanionTheory.CFin
abbrev Idx (r m : ℕ) : Type := Fin r ⊕ Fin m ⊕ Fin r
def frm {A : Type} {n r m : ℕ} (X : Matrix (Fin n) (Fin r) A) (Z : Matrix (Fin n) (Fin m) A)
    (Y : Matrix (Fin n) (Fin r) A) : Matrix (Fin n) (Idx r m) A :=
  Matrix.fromCols X (Matrix.fromCols Z Y)
def cnt {r : ℕ} (S : Finset (Fin r)) (i : Fin r) : ℤ := ((S.filter (· < i)).card : ℤ)
def lev {r : ℕ} (m : ℕ) (S : Finset (Fin r)) : Idx r m → ℤ
  | .inl i => cnt S i - S.card
  | .inr (.inl _) => 0
  | .inr (.inr i) => S.card - cnt S i
def wt {r : ℕ} (m : ℕ) (t : Fin r → ℝ) : Idx r m → ℝ
  | .inl i => t i
  | .inr (.inl _) => 1
  | .inr (.inr i) => (t i)⁻¹
def bd {ι A : Type} [Zero A] (b : ι → ℤ) (M : Matrix ι ι A) : Matrix ι ι A :=
  Matrix.of fun u v => if b u = b v then M u v else 0
open Classical in

def deep {r : ℕ} (t₁ : ℝ) (t : Fin r → ℝ) : Finset (Fin r) :=
  Finset.univ.filter fun j => t₁ < t j ∧ ∀ j' : Fin r, j'.val = j.val + 1 → t₁ * t j' < t j
def StabUpTo {L : Type} [CommRing L] {n r : ℕ} (X : Matrix (Fin n) (Fin r) L) (g : Matrix (Fin n) (Fin n) L)
    (j : Fin r) : Prop :=
  ∀ l : Fin r, l ≤ j → ∃ b : Fin r → L, g *ᵥ (fun a => X a l) = X *ᵥ b ∧ ∀ m : Fin r, j < m → b m = 0
end GlobalTheory.CompanionTheory.CFin
end


