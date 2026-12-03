-- Prove2me | solution 1 for QuadBogolyubov.equation_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:51.974158+00:00
-- url     : https://prove2.me/submissions/99d7130b-9b3b-4105-b814-7217fb311fb7

import Mathlib
import Definitions.hex_2c.hex_5d.Def_QuadBogolyubov_IsQuadraticPoly

set_option autoImplicit false

open QuadBogolyubov

open scoped BigOperators CharTwo

private theorem cube_nonzero_enumeration :
    (Finset.univ.filter (fun ω : Fin 3 → ZMod 2 => ω ≠ 0)) =
      {![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
       ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]} := by
  decide

private theorem exponent_degree_le_two {n : ℕ} (s : Fin n →₀ ℕ)
    (hs : (s.sum fun _ e => e) ≤ 2) :
    s = 0 ∨ (∃ i, s = Finsupp.single i 1) ∨
      (∃ i j, s = Finsupp.single i 1 + Finsupp.single j 1) := by
  classical
  have hc : s.toMultiset.card ≤ 2 := by
    simpa only [Finsupp.card_toMultiset, Function.id_def] using hs
  interval_cases he : s.toMultiset.card
  · left
    simpa [Multiset.toFinsupp_zero] using
      (Finsupp.toMultiset_eq_iff.mp (Multiset.card_eq_zero.mp he))
  · right; left
    obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp he
    exact ⟨i, by simpa using (Finsupp.toMultiset_eq_iff.mp hi)⟩
  · right; right
    obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp he
    refine ⟨i, j, ?_⟩
    simpa only [Multiset.insert_eq_cons, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton] using
      (Finsupp.toMultiset_eq_iff.mp hij)

private theorem monomial_cube {n : ℕ} (s : Fin n →₀ ℕ) (c : ZMod 2)
    (hs : (s.sum fun _ e => e) ≤ 2)
    (x : Fin n → ZMod 2) (h : Fin 3 → (Fin n → ZMod 2)) :
    MvPolynomial.eval x (MvPolynomial.monomial s c) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin 3 → ZMod 2 => ω ≠ 0),
        MvPolynomial.eval (x + ∑ i, ω i • h i) (MvPolynomial.monomial s c) := by
  classical
  rcases exponent_degree_le_two s hs with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · simp [cube_nonzero_enumeration]
  · simp [cube_nonzero_enumeration, MvPolynomial.eval_monomial,
      Finsupp.prod_single_index, Fin.sum_univ_three]
    ring_nf
    simp
  · simp [cube_nonzero_enumeration, MvPolynomial.monomial_add_single,
      MvPolynomial.eval_mul, MvPolynomial.eval_monomial,
      Finsupp.prod_single_index, Fin.sum_univ_three]
    ring_nf
    simp

theorem solution {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2) (hq : IsQuadraticPoly q)
    (x : Fin n → ZMod 2) (h : Fin 3 → (Fin n → ZMod 2)) :
    q x = ∑ ω ∈ Finset.univ.filter (fun ω : Fin 3 → ZMod 2 => ω ≠ 0),
      q (x + ∑ i, ω i • h i) := by
  classical
  obtain ⟨p, hp, hq⟩ := hq
  simp_rw [hq]
  conv_lhs => rw [p.as_sum]
  conv_rhs => arg 2; ext ω; rw [p.as_sum]
  simp_rw [MvPolynomial.eval_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  exact monomial_cube s (p.coeff s) ((MvPolynomial.le_totalDegree hs).trans hp) x h

