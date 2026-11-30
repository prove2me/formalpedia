-- Prove2me | solution 1 for UnaryParityLifting.Exact.Aux.multilinear_eq_of_cube_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:44.067058+00:00
-- url     : https://prove2.me/submissions/29a52033-19b8-4d4a-8cf0-ef9f6158537d

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

open UnaryParityLifting.Exact

namespace BASMult

lemma ml_sub {V : Type*} (p q : MvPolynomial V ℝ) (hp : Multilinear p) (hq : Multilinear q) :
    Multilinear (p - q) := by
  classical
  intro d hd v
  rcases Finset.mem_union.1 (MvPolynomial.support_sub V p q hd) with h | h
  · exact hp d h v
  · exact hq d h v

lemma ml_zero {V : Type*} (r : MvPolynomial V ℝ) (hr : Multilinear r)
    (h : ∀ x : V → Bool, MvPolynomial.eval (fun v => realBit (x v)) r = 0) : r = 0 := by
  classical
  by_contra hne
  have hsupp : r.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hne
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image r.support (fun d => d.support.card) hsupp
  set x : V → Bool := fun v => decide (v ∈ d.support) with hx
  have key := h x
  rw [MvPolynomial.eval_eq] at key
  -- each monomial term
  have hterm : ∀ d' ∈ r.support, r.coeff d' * ∏ i ∈ d'.support, realBit (x i) ^ d' i =
      if d' = d then r.coeff d else 0 := by
    intro d' hd'
    have hd1 : ∀ i ∈ d'.support, d' i = 1 := by
      intro i hi
      have := hr d' hd' i
      have h0 : d' i ≠ 0 := Finsupp.mem_support_iff.1 hi
      omega
    by_cases hsub : d'.support ⊆ d.support
    · have hcard : d'.support.card = d.support.card :=
        le_antisymm (Finset.card_le_card hsub) (hmin d' hd')
      have heqs : d'.support = d.support := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have hdd : d' = d := by
        ext i
        by_cases hi : i ∈ d'.support
        · have hi' : i ∈ d.support := heqs ▸ hi
          have h1 := hr d hd i
          have h0 : d i ≠ 0 := Finsupp.mem_support_iff.1 hi'
          rw [hd1 i hi]; omega
        · have hi' : i ∉ d.support := heqs ▸ hi
          rw [Finsupp.notMem_support_iff.1 hi, Finsupp.notMem_support_iff.1 hi']
      subst hdd
      rw [if_pos rfl]
      rw [Finset.prod_eq_one, mul_one]
      intro i hi
      rw [hd1 i hi]
      simp [hx, realBit, Finsupp.mem_support_iff.1 hi]
    · obtain ⟨i, hi, hni⟩ := Finset.not_subset.1 hsub
      have hne' : d' ≠ d := by rintro rfl; exact hni hi
      rw [if_neg hne']
      rw [Finset.prod_eq_zero hi]
      · simp
      · rw [hd1 i hi]; simp [hx, realBit, Finsupp.notMem_support_iff.1 hni]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' r.support d, if_pos hd] at key
  exact (MvPolynomial.mem_support_iff.1 hd) key

end BASMult

open BASMult in
theorem solution {V : Type*} (p q : MvPolynomial V ℝ)
    (hp : Multilinear p) (hq : Multilinear q)
    (h : ∀ x : V → Bool, MvPolynomial.eval (fun v => realBit (x v)) p =
      MvPolynomial.eval (fun v => realBit (x v)) q) : p = q := by
  have := ml_zero (p - q) (ml_sub p q hp hq) (fun x => by rw [map_sub, h x, sub_self])
  exact sub_eq_zero.1 this
