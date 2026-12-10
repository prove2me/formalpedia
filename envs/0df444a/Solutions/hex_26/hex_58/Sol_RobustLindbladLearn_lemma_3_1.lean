-- Prove2me | solution 1 for RobustLindbladLearn.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T00:13:11.545076+00:00
-- url     : https://prove2.me/submissions/8c9f100e-6cf3-4211-9d53-f41d6826a3ae

import Mathlib
import Definitions.hex_05.hex_1f.Def_RobustLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

open LindbladTolerant.Testing

-- Reused from our accepted RobustLindbladLearn.lemma_3_2 proof (batch H).
theorem rl32_one (x y z w : Bool) :
    ∑ p : Fin 4, onePauli p x y * onePauli p z w =
      if x = w ∧ y = z then (2 : ℂ) else 0 := by
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp [onePauli, Fin.sum_univ_four] <;> ring_nf

theorem rl32_complete {n : ℕ} (x y z w : Qubits n) :
    ∑ P : Pauli n, pauliMatrix P x y * pauliMatrix P z w =
      if x = w ∧ y = z then (2 : ℂ) ^ n else 0 := by
  simp only [pauliMatrix, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i p => onePauli p (x i) (y i) * onePauli p (z i) (w i))]
  simp only [rl32_one]
  by_cases h : x = w ∧ y = z
  · rw [if_pos h]
    rw [Finset.prod_congr rfl (fun i _ => if_pos ⟨congrFun h.1 i, congrFun h.2 i⟩)]
    simp
  · rw [if_neg h]
    have : ∃ i, ¬ (x i = w i ∧ y i = z i) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem rl32_swap4 {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → ι → ι → ι → ι → ℂ) :
    ∑ P, ∑ a, ∑ b, ∑ e, ∑ f, F P a b e f = ∑ a, ∑ b, ∑ e, ∑ f, ∑ P, F P a b e f := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_comm]

/-- `∑_P tr(P X) tr(P Y) = 2^n tr(X Y)`. -/
theorem rl32_first {n : ℕ} (X Y : Op (Qubits n)) :
    ∑ P : Pauli n, (pauliMatrix P * X).trace * (pauliMatrix P * Y).trace =
      2 ^ n * (X * Y).trace := by
  have h : ∀ P : Pauli n, (pauliMatrix P * X).trace * (pauliMatrix P * Y).trace =
      ∑ a, ∑ b, ∑ e, ∑ f, (pauliMatrix P e f * pauliMatrix P a b) * (X f e * Y b a) := by
    intro P
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => by ring))))
  simp only [h]
  rw [rl32_swap4]
  simp only [← Finset.sum_mul, rl32_complete]
  have inner : ∀ x x₁ : Qubits n, ∑ x₂ : Qubits n, ∑ x₃ : Qubits n,
      (if x₂ = x₁ ∧ x₃ = x then (2 : ℂ) ^ n else 0) * (X x₃ x₂ * Y x₁ x) =
        2 ^ n * (X x x₁ * Y x₁ x) := by
    intro x x₁
    rw [Finset.sum_eq_single x₁ (fun b _ hb => Finset.sum_eq_zero (fun c _ => by
      rw [if_neg (fun h => hb h.1), zero_mul])) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg (fun h => hb h.2), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [if_pos ⟨rfl, rfl⟩]
  simp only [inner]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]

/-- `∑_Q tr(Q X Q Y) = 2^n tr X tr Y`. -/

theorem rl31_one_herm (p : Fin 4) (a b : Bool) : star (onePauli p a b) = onePauli p b a := by
  fin_cases p <;> cases a <;> cases b <;> simp [onePauli]

theorem rl31_herm {n : ℕ} (P : Pauli n) (a b : Qubits n) :
    star (pauliMatrix P a b) = pauliMatrix P b a := by
  simp only [pauliMatrix, star_prod, rl31_one_herm]

theorem rl31_swap6 {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → ι → ι → ι → ι → ι → ι → ℂ) :
    ∑ Q, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F Q a b c d e f =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ Q, F Q a b c d e f := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_comm]

/-- `∑_{Q'} tr(L(Q') Y Q' Z) = 2^n ∑ L_{(i,j),(r,s)} Y_{j s} Z_{r i}`. -/
theorem rl31_second {n : ℕ} (L : Super (Qubits n) (Qubits n)) (Y Z : Op (Qubits n)) :
    ∑ Q' : Pauli n, (applySuper L (pauliMatrix Q') * (Y * pauliMatrix Q' * Z)).trace =
      2 ^ n * ∑ i, ∑ j, ∑ r, ∑ s, L (i, j) (r, s) * Y j s * Z r i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, applySuper, Finset.sum_mul,
    Finset.mul_sum]
  rw [rl31_swap6]
  have e : ∀ (i j x x₁ x₂ i₁ : Qubits n), ∑ Q' : Pauli n,
      L (i, j) (x₂, i₁) * pauliMatrix Q' x₂ i₁ * (Y j x₁ * pauliMatrix Q' x₁ x * Z x i) =
        if x₂ = x ∧ i₁ = x₁ then 2 ^ n * (L (i, j) (x₂, i₁) * Y j x₁ * Z x i) else 0 := by
    intro i j x x₁ x₂ i₁
    have : ∀ Q' : Pauli n, L (i, j) (x₂, i₁) * pauliMatrix Q' x₂ i₁ * (Y j x₁ * pauliMatrix Q' x₁ x * Z x i)
        = (pauliMatrix Q' x₂ i₁ * pauliMatrix Q' x₁ x) * (L (i, j) (x₂, i₁) * Y j x₁ * Z x i) := by
      intro Q'; ring
    rw [Finset.sum_congr rfl (fun Q' _ => this Q'), ← Finset.sum_mul, rl32_complete]
    split_ifs <;> simp
  have hc : ∀ (c d : Qubits n) (f : Qubits n → Qubits n → ℂ),
      ∑ a, ∑ b, (if a = c ∧ b = d then f a b else 0) = f c d := by
    intro c d f
    rw [Finset.sum_eq_single c (fun a _ ha => Finset.sum_eq_zero (fun b _ => if_neg (fun h => ha h.1)))
      (by simp)]
    rw [Finset.sum_eq_single d (fun b _ hb => if_neg (fun h => hb h.2)) (by simp)]
    exact if_pos ⟨rfl, rfl⟩
  simp only [e, hc]

namespace RobustLindbladLearn

theorem rl31_main (n : ℕ) (L : SOp n) (P Q : Pauli n) :
    chi L P Q = ((2 : ℂ) ^ (3 * n))⁻¹ *
      ∑ P' : Pauli n, ∑ Q' : Pauli n, ptm L P' Q' * (pm P' * pm Q * pm Q' * pm P).trace := by
  rw [Finset.sum_comm]
  have hA : ∀ Q' : Pauli n, ∑ P' : Pauli n, ptm L P' Q' * (pm P' * pm Q * pm Q' * pm P).trace =
      (applySuper L (pauliMatrix Q') * (pauliMatrix Q * pauliMatrix Q' * pauliMatrix P)).trace := by
    intro Q'
    have e : ∀ P' : Pauli n, ptm L P' Q' * (pm P' * pm Q * pm Q' * pm P).trace =
        (pauliMatrix P' * applySuper L (pauliMatrix Q')).trace *
          (pauliMatrix P' * (pauliMatrix Q * pauliMatrix Q' * pauliMatrix P)).trace / 2 ^ n := by
      intro P'
      simp only [ptm, pm, app, Matrix.mul_assoc]
      ring
    rw [Finset.sum_congr rfl (fun P' _ => e P'), ← Finset.sum_div, rl32_first]
    field_simp
  simp only [hA, rl31_second]
  unfold chi frobeniusInner
  simp only [lr, leftRight, pm, star_mul', rl31_herm, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.sum_prod_type]
  have hs : ∀ i j r s' : Qubits n,
      pauliMatrix P r i * pauliMatrix Q j s' * L (i, j) (r, s') =
        L (i, j) (r, s') * pauliMatrix Q j s' * pauliMatrix P r i := fun _ _ _ _ => by ring
  simp only [hs]
  have h2 : ((2 : ℂ) ^ (3 * n))⁻¹ * 2 ^ n = ((((2 ^ n : ℕ)) : ℂ) ^ 2)⁻¹ := by
    push_cast
    rw [← pow_mul, show 3 * n = n + n * 2 by ring, pow_add]
    field_simp
  rw [← mul_assoc, h2, div_eq_inv_mul]

end RobustLindbladLearn

open RobustLindbladLearn in
theorem solution (n : ℕ) (L : SOp n) (P Q : Pauli n) :
    chi L P Q = ((2 : ℂ) ^ (3 * n))⁻¹ *
      ∑ P' : Pauli n, ∑ Q' : Pauli n, ptm L P' Q' * (pm P' * pm Q * pm Q' * pm P).trace :=
  RobustLindbladLearn.rl31_main n L P Q
