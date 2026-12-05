-- Prove2me | Definitions.hex_32.hex_dc.Def_WeilConjectures_Tsen_CommonZero
-- name    : WeilConjectures_Tsen_CommonZero
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:47:17.970889+00:00
-- url     : https://prove2.me/theorems/32dcd98a-e663-5d55-8364-4b0ae448a154
-- title:
--   A chain of primes in a polynomial ring and the height of the ideal of the origin
-- statement:
--   For a field $k$ and $N$ variables: `killBelow i` sets the variables $X_j$, $j<i$, to $0$; `chainPrime i` is its kernel, a prime ideal. These primes form a strictly increasing chain of length $N$ ending at the ideal $(X_1,\dots,X_N)$, whose height is therefore at least $N$. This is a step towards: over an algebraically closed field, fewer than $N$ homogeneous forms of positive degree in $N$ variables have a common nonzero zero.
-- source:
--   Auxiliary material of this formalization (commutative algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A chain of primes in a polynomial ring and the height of the ideal of the origin -/

noncomputable section

open MvPolynomial

namespace WeilConjectures.Tsen

variable {k : Type} [Field k] {N : ℕ}

/-- The substitution setting the variables `X_j`, `j < i`, to zero. -/
def killBelow (i : ℕ) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin N) k :=
  aeval fun j ↦ if (j : ℕ) < i then 0 else X j

lemma killBelow_X (i : ℕ) (j : Fin N) :
    killBelow (k := k) i (X j) = if (j : ℕ) < i then 0 else X j := by
  simp [killBelow]

lemma killBelow_comp (i : ℕ) :
    (killBelow (k := k) (N := N) (i + 1)).comp (killBelow i) = killBelow (i + 1) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, killBelow_X]
  by_cases h : (j : ℕ) < i
  · simp [h, Nat.lt_succ_of_lt h]
  · simp [h, killBelow_X]

/-- The prime ideal `(X_0, …, X_{i-1})`, kernel of `killBelow i`. -/
def chainPrime (i : ℕ) : PrimeSpectrum (MvPolynomial (Fin N) k) :=
  ⟨RingHom.ker (killBelow (k := k) i).toRingHom, RingHom.ker_isPrime _⟩

lemma chainPrime_lt (i : ℕ) (hi : i < N) : chainPrime (k := k) (N := N) i < chainPrime (i + 1) := by
  refine lt_of_le_of_ne (fun p hp ↦ ?_) (fun h ↦ ?_)
  · change killBelow (i + 1) p = 0
    rw [← killBelow_comp i, AlgHom.comp_apply]
    change killBelow i p = 0 at hp
    rw [hp, map_zero]
  · have hX : (X ⟨i, hi⟩ : MvPolynomial (Fin N) k) ∈ (chainPrime (k := k) (i + 1)).asIdeal := by
      change killBelow (i + 1) (X ⟨i, hi⟩) = 0
      simp [killBelow_X]
    rw [← h] at hX
    change killBelow i (X ⟨i, hi⟩) = 0 at hX
    simp [killBelow_X] at hX

lemma chainPrime_N : (chainPrime (k := k) (N := N) N).asIdeal = RingHom.ker (constantCoeff (σ := Fin N) (R := k)) := by
  ext p
  change killBelow N p = 0 ↔ constantCoeff p = 0
  have : killBelow (k := k) (N := N) N = (Algebra.ofId k _).comp (aeval (fun _ ↦ (0 : k))) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [killBelow_X, j.2]
  have h0 : aeval (fun _ : Fin N ↦ (0 : k)) p = constantCoeff p := by
    rw [show (fun _ : Fin N ↦ (0 : k)) = 0 from rfl, MvPolynomial.aeval_zero]
    rfl
  rw [this, AlgHom.comp_apply, h0]
  constructor
  · intro h
    exact (C_injective (Fin N) k) (by simpa using h)
  · intro h
    simp [h]

lemma le_height_ker_constantCoeff :
    (N : ℕ∞) ≤ (RingHom.ker (constantCoeff (σ := Fin N) (R := k))).height := by
  let p : LTSeries (PrimeSpectrum (MvPolynomial (Fin N) k)) :=
    { length := N
      toFun := fun i ↦ chainPrime i
      step := fun i ↦ chainPrime_lt i i.2 }
  have h := Order.length_le_height_last (p := p)
  rw [← chainPrime_N (k := k), PrimeSpectrum.height_eq_orderHeight]
  exact h

end WeilConjectures.Tsen


