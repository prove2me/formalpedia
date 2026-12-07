-- Prove2me | solution 1 for CorrBoundsPoly.ExactDegree.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:13:56.230649+00:00
-- url     : https://prove2.me/submissions/53fde256-c234-4312-af79-c764f1ae7bfb

import Mathlib
import Definitions.hex_5e.hex_65.Def_CorrBoundsPoly_ExactDegree_Rho
import Definitions.hex_de.hex_c1.Def_CorrBoundsPoly_ExactDegree_ElemSym

set_option autoImplicit false

namespace CB32
open CorrBoundsPoly.ExactDegree MvPolynomial

theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

/-- Evaluation of `σ_{j,m}` at a point of `F₂^m` is `C(|x|, j) mod 2`. -/
theorem eval_sigma (m j : ℕ) (x : Fin m → ZMod 2) :
    MvPolynomial.eval x (sigma j m) = (((hw x).choose j : ℕ) : ZMod 2) := by
  classical
  set S := Finset.univ.filter (fun i => x i = 1) with hS
  have hprod : ∀ t : Finset (Fin m), (∏ i ∈ t, x i) = if t ⊆ S then 1 else 0 := by
    intro t
    split_ifs with h
    · exact Finset.prod_eq_one (fun i hi => by
        have := h hi; simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this)
    · rw [Finset.not_subset] at h
      obtain ⟨i, hi, hiS⟩ := h
      apply Finset.prod_eq_zero hi
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
      rcases zmod2_cases (x i) with h0 | h0
      · exact h0
      · exact absurd h0 hiS
  simp only [sigma, esymm, map_sum, map_prod, eval_X]
  rw [Finset.sum_congr rfl (fun t _ => hprod t), Finset.sum_boole]
  congr 1
  have : (Finset.powersetCard j Finset.univ).filter (fun t => t ⊆ S) = Finset.powersetCard j S := by
    ext t; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [this, Finset.card_powersetCard]
  rfl

/-- Lucas mod 2, product form over the first `N` bit positions, for `k < 2^N`. -/
theorem lucas2 (N : ℕ) : ∀ n k : ℕ, k < 2 ^ N →
    ((n.choose k : ℕ) : ZMod 2) =
      ∏ t ∈ Finset.range N, (if k.testBit t then (if n.testBit t then (1 : ZMod 2) else 0) else 1) := by
  induction N with
  | zero => intro n k hk; simp at hk; subst hk; simp
  | succ N ih =>
    intro n k hk
    rw [Finset.prod_range_succ']
    simp only [Nat.testBit_succ]
    rw [← ih (n / 2) (k / 2) (by rw [pow_succ] at hk; omega)]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hl := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := k))
    rw [← ZMod.natCast_eq_natCast_iff] at hl
    rw [hl]; push_cast
    rw [mul_comm]; congr 1
    simp only [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2 <;>
      rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2 <;> simp [hk2, hn2]

theorem lucas2' (n k : ℕ) :
    ((n.choose k : ℕ) : ZMod 2) =
      ∏ t ∈ (Finset.range (k + 1)).filter (fun t => k.testBit t),
        (if n.testBit t then (1 : ZMod 2) else 0) := by
  rw [Finset.prod_filter]
  exact lucas2 (k + 1) n k (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))

theorem part2 (m a : ℕ) (x : Fin m → ZMod 2) :
    MvPolynomial.eval x (sigma (2 ^ a) m) = if (hw x).testBit a then 1 else 0 := by
  rw [eval_sigma, lucas2']
  have : (Finset.range (2 ^ a + 1)).filter (fun t => (2 ^ a).testBit t) = {a} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_two_pow, decide_eq_true_eq,
      Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact h.symm
    · rintro rfl; exact ⟨by have := Nat.lt_two_pow_self (n := t); omega, rfl⟩
  rw [this, Finset.prod_singleton]

theorem totalDegree_sigma_le (m j : ℕ) : (sigma j m).totalDegree ≤ j := by
  classical
  simp only [sigma, esymm]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht => ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finset.mem_powersetCard] at ht
  rw [Finset.sum_congr rfl (fun i _ => totalDegree_X (R := ZMod 2) i)]
  simp [ht.2]


theorem mod_eq_iff (n r a : ℕ) (hr : r < 2 ^ a) :
    n % 2 ^ a = r ↔ ∀ t < a, n.testBit t = r.testBit t := by
  constructor
  · rintro rfl t ht; simp [Nat.testBit_mod_two_pow, ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_mod_two_pow]
    by_cases ht : t < a
    · simp [ht, h t ht]
    · simp only [ht, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num)
        (by omega)))).symm

theorem part3 (m a : ℕ) (g : ℕ → ZMod 2) :
    HasDegLE (fun x : Fin m → ZMod 2 => g (hw x % 2 ^ a)) (2 ^ a - 1) := by
  classical
  let b : ℕ → ℕ → ZMod 2 := fun r t => if r.testBit t then 0 else 1
  let P : MvPolynomial (Fin m) (ZMod 2) := ∑ r ∈ Finset.range (2 ^ a),
    C (g r) * ∏ t ∈ Finset.range a, (sigma (2 ^ t) m + C (b r t))
  refine ⟨P, ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ t ∈ Finset.range a, (sigma (2 ^ t) m + C (b r t)).totalDegree
        ≤ ∑ t ∈ Finset.range a, 2 ^ t := Finset.sum_le_sum (f := fun t =>
          (sigma (2 ^ t) m + C (b r t)).totalDegree) fun t _ => by
          refine (totalDegree_add _ _).trans (max_le (totalDegree_sigma_le m _) ?_)
          rw [totalDegree_C]; exact Nat.zero_le _
      _ = 2 ^ a - 1 := by
          rw [Nat.geomSum_eq (le_refl 2)]; simp
  · intro x
    simp only [P, map_sum, map_mul, map_prod, map_add, eval_C, part2]
    have hfac : ∀ r t, ((if (hw x).testBit t then (1 : ZMod 2) else 0) + b r t) =
        if (hw x).testBit t = r.testBit t then 1 else 0 := by
      intro r t
      simp only [b]
      cases (hw x).testBit t <;> cases r.testBit t <;> decide
    simp only [hfac, Finset.prod_boole]
    have hlt : hw x % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by positivity)
    rw [Finset.sum_eq_single (hw x % 2 ^ a)]
    · rw [if_pos (fun t ht => by
        rw [Finset.mem_range] at ht; exact ((mod_eq_iff _ _ a hlt).mp rfl t ht))]
      ring
    · intro r hr hne
      rw [if_neg, mul_zero]
      intro hall
      apply hne
      exact ((mod_eq_iff (hw x) r a (Finset.mem_range.mp hr)).mpr
        (fun t ht => hall t (Finset.mem_range.mpr ht))).symm
    · intro h; exact absurd (Finset.mem_range.mpr hlt) h

end CB32

open CorrBoundsPoly.ExactDegree in
theorem solution (m : ℕ) :
    (∀ (j : ℕ) (x : Fin m → ZMod 2),
      MvPolynomial.eval x (sigma j m) = (((hw x).choose j : ℕ) : ZMod 2) ∧
        (((hw x).choose j : ℕ) : ZMod 2) =
          ∏ t ∈ (Finset.range (j + 1)).filter (fun t => j.testBit t),
            (if (hw x).testBit t then (1 : ZMod 2) else 0)) ∧
    (∀ (a : ℕ) (x : Fin m → ZMod 2),
      MvPolynomial.eval x (sigma (2 ^ a) m) = if (hw x).testBit a then 1 else 0) ∧
    (∀ (a : ℕ) (g : ℕ → ZMod 2), HasDegLE (fun x : Fin m → ZMod 2 => g (hw x % 2 ^ a)) (2 ^ a - 1)) :=
  ⟨fun j x => ⟨CB32.eval_sigma m j x, CB32.lucas2' _ _⟩, fun a x => CB32.part2 m a x,
    fun a g => CB32.part3 m a g⟩
