-- Prove2me | solution 1 for StabExtentRank.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-07T22:18:47.861344+00:00
-- url     : https://prove2.me/submissions/28e3cef3-9145-4915-a627-e7b6bdd76d87

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic

-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Formalizes `StabExtentRank.lemma_2_2` (0698bb9a-a351-585d-bf1a-32f02da812a7).

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

private lemma zmod2_1_ne_0 : (1 : ZMod 2) ≠ 0 := by decide
private lemma zmod2_0_ne_1 : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_1_add_1 : (1 : ZMod 2) + 1 = 0 := by decide
private lemma zmod2_val_0 : ZMod.val (0 : ZMod 2) = 0 := rfl
private lemma zmod2_val_1 : ZMod.val (1 : ZMod 2) = 1 := rfl

private lemma zmod2_eq_0_or_1 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩; match v, hv with | 0, _ => left; rfl | 1, _ => right; rfl

private lemma sigma1_trace_mul (a₁ b₁ a₂ b₂ : ZMod 2) :
    ∑ x : Bool, ∑ y : Bool, sigma1 a₁ b₁ x y * sigma1 a₂ b₂ y x =
      if a₁ = a₂ ∧ b₁ = b₂ then (2 : ℂ) else 0 := by
  rcases zmod2_eq_0_or_1 a₁ with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b₁ with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 a₂ with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b₂ with rfl | rfl <;>
    simp [sigma1, bit, Fintype.sum_bool, zmod2_val_0, zmod2_val_1,
      zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1] <;> norm_num

private noncomputable def tau1 (a b : ZMod 2) : ℂ :=
  if a = 1 ∧ b = 1 then -1 else 1

private lemma tau1_eq_one_or_neg_one (a b : ZMod 2) : tau1 a b = 1 ∨ tau1 a b = -1 := by
  unfold tau1; split_ifs <;> simp

private lemma sigma1_transpose (a b : ZMod 2) (y x : Bool) :
    sigma1 a b x y = tau1 a b * sigma1 a b y x := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  cases y <;> cases x <;>
    simp [sigma1, bit, tau1, zmod2_val_0, zmod2_val_1,
      zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1]

private lemma prod_one_or_neg_one {α : Type*} (s : Finset α) (f : α → ℂ)
    (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    (∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases hf a (Finset.mem_insert_self a s) with h1 | h1 <;>
    rcases ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) with h2 | h2 <;>
    simp [h1, h2]

/-- Lemma 2.2 (Pauli trace and transpose identities; arXiv:2610.06819v1, p. 7). -/
theorem lemma_2_2 (n : ℕ) :
    (∀ p q : PBar n, (pauliW p * pauliW q).trace = if p = q then (2 : ℂ) ^ n else 0) ∧
    (∀ p : PBar n, ∃ τ : ℂ, (τ = 1 ∨ τ = -1) ∧ (pauliW p)ᵀ = τ • pauliW p) := by
  constructor
  · intro p q
    have htr : (pauliW p * pauliW q).trace =
        ∑ f : Fin n → Bool × Bool, ∏ i : Fin n,
          sigma1 (p.1 i) (p.2 i) (f i).1 (f i).2 * sigma1 (q.1 i) (q.2 i) (f i).2 (f i).1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliW, Matrix.of_apply]
      rw [← Fintype.sum_prod_type']
      let e : Bits n × Bits n ≃ (Fin n → Bool × Bool) :=
        { toFun := fun xy i => (xy.1 i, xy.2 i)
          invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv e _ _ fun xy => ?_
      simp only [e, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
    rw [htr, ← Fintype.prod_sum (fun i (z : Bool × Bool) => sigma1 (p.1 i) (p.2 i) z.1 z.2 * sigma1 (q.1 i) (q.2 i) z.2 z.1)]
    have hinner : ∀ i : Fin n,
        (∑ z : Bool × Bool, sigma1 (p.1 i) (p.2 i) z.1 z.2 * sigma1 (q.1 i) (q.2 i) z.2 z.1) =
          if p.1 i = q.1 i ∧ p.2 i = q.2 i then (2 : ℂ) else 0 := by
      intro i
      rw [Fintype.sum_prod_type]
      exact sigma1_trace_mul (p.1 i) (p.2 i) (q.1 i) (q.2 i)
    simp_rw [hinner]
    by_cases hpq : p = q
    · subst hpq
      simp
    · rw [if_neg hpq]
      have hne : ∃ i : Fin n, ¬ (p.1 i = q.1 i ∧ p.2 i = q.2 i) := by
        by_contra hall
        push Not at hall
        apply hpq
        ext i
        · exact (hall i).1
        · exact (hall i).2
      rcases hne with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · intro p
    refine ⟨∏ i : Fin n, tau1 (p.1 i) (p.2 i),
      prod_one_or_neg_one Finset.univ _ (fun i _ => tau1_eq_one_or_neg_one _ _), ?_⟩
    ext y x
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, pauliW, Matrix.of_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => sigma1_transpose (p.1 i) (p.2 i) (y i) (x i)

end StabExtentRank

theorem solution (n : ℕ) :
    (∀ p q : StabExtentRank.PBar n,
      (StabExtentRank.pauliW p * StabExtentRank.pauliW q).trace = if p = q then (2 : ℂ) ^ n else 0) ∧
    (∀ p : StabExtentRank.PBar n,
      ∃ τ : ℂ, (τ = 1 ∨ τ = -1) ∧ (StabExtentRank.pauliW p)ᵀ = τ • StabExtentRank.pauliW p) :=
  StabExtentRank.lemma_2_2 n
