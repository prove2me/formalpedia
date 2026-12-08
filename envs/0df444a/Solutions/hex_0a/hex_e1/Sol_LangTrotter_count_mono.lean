-- Prove2me | solution 1 for LangTrotter.count_mono
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-08T02:07:12.848213+00:00
-- url     : https://prove2.me/submissions/6f7a7bc3-1e9c-446a-9508-ef3dac5acc68

import Mathlib

/-!
The target statement is phrased with the definitions `LangTrotter.count`, `LangTrotter.ModelGood`,
`LangTrotter.trace`, `LangTrotter.pointCount`, `LangTrotter.discriminant`, which are declared in the
target theorem's own preamble and are therefore not available from any importable module.
They are restated verbatim below under the namespace `LangTrotterCount`; each is a plain `def`
with the same body, so the statement of `solution` is definitionally equal to the target.
-/

namespace LangTrotterCount

noncomputable section

-- Integral short equation E : y² = x³ + A*x + B.
def discriminant (A B : ℤ) : ℤ := -16 * (4 * A ^ 3 + 27 * B ^ 2)

-- At primes p this is exactly 1 + the number of affine solutions over F_p.
def pointCount (A B : ℤ) (p : ℕ) : ℕ :=
  1 + Nat.card {xy : ZMod p × ZMod p //
    xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)}

def trace (A B : ℤ) (p : ℕ) : ℤ :=
  (p : ℤ) + 1 - (pointCount A B p : ℤ)

def ModelGood (A B : ℤ) (p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ (p : ℤ) ∣ discriminant A B

-- The interval is inclusive: primes p ≤ N, not p < N.
def count (A B a : ℤ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter fun p =>
    ModelGood A B p ∧ trace A B p = a).card

end

end LangTrotterCount

theorem solution (A B a : ℤ) {M N : ℕ} (hMN : M ≤ N) :
    LangTrotterCount.count A B a M ≤ LangTrotterCount.count A B a N := by
  classical
  unfold LangTrotterCount.count
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hMN)))
