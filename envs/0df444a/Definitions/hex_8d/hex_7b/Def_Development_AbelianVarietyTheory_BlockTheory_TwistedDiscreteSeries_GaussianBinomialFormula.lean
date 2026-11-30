-- Prove2me | Definitions.hex_8d.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialFormula
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:26:34.385057+00:00
-- url     : https://prove2.me/theorems/8d7b2c5f-205c-4afd-99b2-b2a25b4806af
-- title:
--   Gaussian Binomial Formula
-- statement:
--   Definitions and structural lemmas for Gaussian Binomial Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/GaussianBinomialFormula.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
namespace GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula
def gaussBinom (q m : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun j => Nat.casesOn j 1 fun _ => 0)
    (fun m b j => Nat.casesOn j 1 fun j => b (j + 1) + q ^ (m - j) * b j) m
theorem gaussBinom_succ_succ (q m j : ℕ) :
    gaussBinom q (m + 1) (j + 1) = gaussBinom q m (j + 1) + q ^ (m - j) * gaussBinom q m j := rfl
def SubspaceCount : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (V : Type) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (j : ℕ),
    Nat.card {L : Submodule k V // finrank k L = j} = gaussBinom (Nat.card k) (finrank k V) j
def OverspaceCount : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (r : ℕ) (U : Submodule k (Fin r → k)) (j : ℕ),
    Nat.card {L : Submodule k (Fin r → k) // U ≤ L ∧ finrank k ((Fin r → k) ⧸ L) = j} =
      gaussBinom (Nat.card k) (r - finrank k U) j
def GaussFormula : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (R : Type) [CommRing R] (Y : R) (m : ℕ),
    ∑ j ∈ Finset.range (m + 1),
        (-1 : R) ^ j * (Nat.card k : R) ^ (j * (j - 1) / 2) *
          (gaussBinom (Nat.card k) m j : R) * Y ^ j =
      ∏ i ∈ Finset.range m, (1 - (Nat.card k : R) ^ i * Y)
def Statement : Prop := SubspaceCount ∧ OverspaceCount ∧ GaussFormula
example : gaussBinom 2 2 1 = 3 ∧ gaussBinom 2 3 1 = 7 ∧ gaussBinom 2 3 2 = 7 ∧
    gaussBinom 2 4 2 = 35 ∧ gaussBinom 3 4 2 = 130 := by decide
example (Y : ℤ) : ∑ j ∈ Finset.range (3 + 1),
    (-1 : ℤ) ^ j * ((3 : ℕ) : ℤ) ^ (j * (j - 1) / 2) * (gaussBinom 3 3 j : ℤ) * Y ^ j =
      ∏ i ∈ Finset.range 3, (1 - ((3 : ℕ) : ℤ) ^ i * Y) := by
  have hzero (m : ℕ) : gaussBinom 3 m 0 = 1 := by cases m <;> rfl
  have hsucc (j : ℕ) : gaussBinom 3 0 (j + 1) = 0 := rfl
  simp [Finset.sum_range_succ, Finset.prod_range_succ, gaussBinom_succ_succ, hzero, hsucc]
  ring
end GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula


