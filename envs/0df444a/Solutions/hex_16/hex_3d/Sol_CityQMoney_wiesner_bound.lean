-- Prove2me | solution 1 for CityQMoney.wiesner_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:14.080009+00:00
-- url     : https://prove2.me/submissions/f948e1e5-d9ab-453e-b894-9a8e8429a6a3

import Mathlib
import Definitions.hex_1b.hex_02.Def_CityQMoney

open scoped BigOperators Matrix ComplexOrder

namespace CityQMoney
open CityPRS

lemma wb_sum_cons {n : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin (n + 1) → Bool) → M) :
    ∑ x, f x = ∑ b : Bool, ∑ x' : Fin n → Bool, f (Fin.cons b x') := by
  rw [← Fintype.sum_prod_type (f := fun p : Bool × (Fin n → Bool) => f (Fin.cons p.1 p.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
    (fun p : Bool × (Fin n → Bool) => f (Fin.cons p.1 p.2)) f (fun p => rfl)).symm

lemma wNote_cons {n : ℕ} (θ₀ x₀ b : Bool) (θ x y : Fin n → Bool) :
    wNote (Fin.cons θ₀ θ : Fin (n + 1) → Bool) (Fin.cons x₀ x) (Fin.cons b y) =
      wQubit θ₀ x₀ b * wNote θ x y := by
  simp [wNote, Fin.prod_univ_succ]

lemma wQubit_real (θ x y : Bool) : star (wQubit θ x y) = wQubit θ x y := by
  unfold wQubit
  split_ifs <;> simp

lemma wNote_real {n : ℕ} (θ x y : Fin n → Bool) : star (wNote θ x y) = wNote θ x y := by
  simp only [wNote, star_prod, wQubit_real]

lemma wb_four_real (x a b c : ℝ) :
    x * x + 1 / 4 * ((x + a + b + c) * (x + a + b + c)) ≤
      3 / 2 * (x * x + a * a + b * b + c * c) := by
  nlinarith [sq_nonneg (x - (a + b + c)), sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

lemma wb_four (u a b c : ℂ) :
    Complex.normSq u + 1 / 4 * Complex.normSq (u + a + b + c) ≤
      3 / 2 * (Complex.normSq u + Complex.normSq a + Complex.normSq b + Complex.normSq c) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  have h1 := wb_four_real u.re a.re b.re c.re
  have h2 := wb_four_real u.im a.im b.im c.im
  linarith

lemma wb_par (E O : ℂ) : Complex.normSq (E + O) + Complex.normSq (E - O) =
    2 * Complex.normSq E + 2 * Complex.normSq O := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  ring

/-- The single-qubit bound: the operator `∑_{θ,x} |ψψψ⟩⟨ψψψ|` has norm at most `3/2`. -/
lemma wb_base (u : Bool → Bool → Bool → ℂ) :
    ∑ θ, ∑ x, Complex.normSq (∑ b₁, ∑ b₂, ∑ b₃,
        wQubit θ x b₁ * wQubit θ x b₂ * wQubit θ x b₃ * u b₁ b₂ b₃) ≤
      3 / 2 * ∑ b₁, ∑ b₂, ∑ b₃, Complex.normSq (u b₁ b₂ b₃) := by
  have hs : Complex.normSq (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 3) = 1 / 8 := by
    rw [map_pow, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h00 : (∑ b₁, ∑ b₂, ∑ b₃, wQubit false false b₁ * wQubit false false b₂ *
      wQubit false false b₃ * u b₁ b₂ b₃) = u false false false := by
    simp [wQubit]
  have h01 : (∑ b₁, ∑ b₂, ∑ b₃, wQubit false true b₁ * wQubit false true b₂ *
      wQubit false true b₃ * u b₁ b₂ b₃) = u true true true := by
    simp [wQubit]
  have h10 : (∑ b₁, ∑ b₂, ∑ b₃, wQubit true false b₁ * wQubit true false b₂ *
      wQubit true false b₃ * u b₁ b₂ b₃) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 3 *
        ((u false false false + u false true true + u true false true + u true true false) +
         (u true true true + u true false false + u false true false + u false false true)) := by
    simp [wQubit, div_eq_mul_inv]; ring
  have h11 : (∑ b₁, ∑ b₂, ∑ b₃, wQubit true true b₁ * wQubit true true b₂ *
      wQubit true true b₃ * u b₁ b₂ b₃) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 3 *
        ((u false false false + u false true true + u true false true + u true true false) -
         (u true true true + u true false false + u false true false + u false false true)) := by
    simp [wQubit, div_eq_mul_inv]; ring
  have key : ∀ F : Bool → Bool → ℂ, ∑ θ, ∑ x, Complex.normSq (F θ x) =
      Complex.normSq (F true true) + Complex.normSq (F true false) +
        (Complex.normSq (F false true) + Complex.normSq (F false false)) := by
    intro F; simp only [Fintype.sum_bool]
  rw [key, h00, h01, h10, h11]
  simp only [Fintype.sum_bool, map_mul, hs]
  have p := wb_par (u false false false + u false true true + u true false true + u true true false)
    (u true true true + u true false false + u false true false + u false false true)
  have f1 := wb_four (u false false false) (u false true true) (u true false true)
    (u true true false)
  have f2 := wb_four (u true true true) (u true false false) (u false true false)
    (u false false true)
  linarith

lemma wb_reorder {N M : Type*} [Fintype N] [AddCommMonoid M]
    (F : Bool → N → Bool → N → Bool → N → M) :
    ∑ b₁, ∑ o₁, ∑ b₂, ∑ o₂, ∑ b₃, ∑ a, F b₁ o₁ b₂ o₂ b₃ a =
      ∑ o₁, ∑ o₂, ∑ a, ∑ b₁, ∑ b₂, ∑ b₃, F b₁ o₁ b₂ o₂ b₃ a := by
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]

lemma wb_reorder2 {N M : Type*} [Fintype N] [AddCommMonoid M]
    (F : Bool → Bool → N → N → N → M) :
    ∑ θ, ∑ x, ∑ o₁, ∑ o₂, ∑ a, F θ x o₁ o₂ a = ∑ o₁, ∑ o₂, ∑ a, ∑ θ, ∑ x, F θ x o₁ o₂ a := by
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]

lemma wb_key : ∀ (n : ℕ) (v : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → ℂ),
    ∑ θ, ∑ x, Complex.normSq (∑ o₁, ∑ o₂, ∑ a,
        wNote θ x o₁ * wNote θ x o₂ * wNote θ x a * v o₁ o₂ a) ≤
      (3 / 2 : ℝ) ^ n * ∑ o₁, ∑ o₂, ∑ a, Complex.normSq (v o₁ o₂ a)
  | 0, v => by simp [wNote]
  | n + 1, v => by
    simp only [wb_sum_cons, wNote_cons]
    have hin : ∀ (θ₀ x₀ : Bool) (θ x : Fin n → Bool),
        (∑ b₁, ∑ o₁, ∑ b₂, ∑ o₂, ∑ b₃, ∑ a : Fin n → Bool,
          wQubit θ₀ x₀ b₁ * wNote θ x o₁ * (wQubit θ₀ x₀ b₂ * wNote θ x o₂) *
            (wQubit θ₀ x₀ b₃ * wNote θ x a) *
            v (Fin.cons b₁ o₁) (Fin.cons b₂ o₂) (Fin.cons b₃ a)) =
        ∑ o₁, ∑ o₂, ∑ a, wNote θ x o₁ * wNote θ x o₂ * wNote θ x a *
          (∑ b₁, ∑ b₂, ∑ b₃, wQubit θ₀ x₀ b₁ * wQubit θ₀ x₀ b₂ * wQubit θ₀ x₀ b₃ *
            v (Fin.cons b₁ o₁) (Fin.cons b₂ o₂) (Fin.cons b₃ a)) := by
      intro θ₀ x₀ θ x
      rw [wb_reorder]
      apply Finset.sum_congr rfl; intro o₁ _
      apply Finset.sum_congr rfl; intro o₂ _
      apply Finset.sum_congr rfl; intro a _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b₁ _
      apply Finset.sum_congr rfl; intro b₂ _
      apply Finset.sum_congr rfl; intro b₃ _
      ring
    simp only [hin]
    calc _ = ∑ θ₀ : Bool, ∑ x₀ : Bool, ∑ θ : Fin n → Bool, ∑ x : Fin n → Bool,
          Complex.normSq (∑ o₁, ∑ o₂, ∑ a, wNote θ x o₁ * wNote θ x o₂ * wNote θ x a *
          (∑ b₁, ∑ b₂, ∑ b₃, wQubit θ₀ x₀ b₁ * wQubit θ₀ x₀ b₂ * wQubit θ₀ x₀ b₃ *
            v (Fin.cons b₁ o₁) (Fin.cons b₂ o₂) (Fin.cons b₃ a))) := by
          apply Finset.sum_congr rfl; intro θ₀ _
          exact Finset.sum_comm
      _ ≤ ∑ θ₀ : Bool, ∑ x₀ : Bool, (3 / 2 : ℝ) ^ n * ∑ o₁ : Fin n → Bool,
          ∑ o₂ : Fin n → Bool, ∑ a : Fin n → Bool,
          Complex.normSq (∑ b₁, ∑ b₂, ∑ b₃, wQubit θ₀ x₀ b₁ * wQubit θ₀ x₀ b₂ * wQubit θ₀ x₀ b₃ *
            v (Fin.cons b₁ o₁) (Fin.cons b₂ o₂) (Fin.cons b₃ a)) :=
          Finset.sum_le_sum (fun θ₀ _ => Finset.sum_le_sum (fun x₀ _ => wb_key n _))
      _ = (3 / 2 : ℝ) ^ n * ∑ o₁ : Fin n → Bool, ∑ o₂ : Fin n → Bool, ∑ a : Fin n → Bool,
          ∑ θ₀ : Bool, ∑ x₀ : Bool,
          Complex.normSq (∑ b₁, ∑ b₂, ∑ b₃, wQubit θ₀ x₀ b₁ * wQubit θ₀ x₀ b₂ * wQubit θ₀ x₀ b₃ *
            v (Fin.cons b₁ o₁) (Fin.cons b₂ o₂) (Fin.cons b₃ a)) := by
          simp only [← Finset.mul_sum]
          rw [wb_reorder2]
      _ ≤ (3 / 2 : ℝ) ^ n * ∑ o₁ : Fin n → Bool, ∑ o₂ : Fin n → Bool, ∑ a : Fin n → Bool,
          3 / 2 * ∑ b₁, ∑ b₂, ∑ b₃,
            Complex.normSq (v (Fin.cons b₁ o₁) (Fin.cons b₂ o₂) (Fin.cons b₃ a)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun o₁ _ => Finset.sum_le_sum (fun o₂ _ =>
            Finset.sum_le_sum (fun a _ => wb_base _)))
      _ = _ := by
          rw [wb_reorder]
          simp only [← Finset.mul_sum]
          ring

lemma wb_succ {n : ℕ} (Φ : Channel (Fin n → Bool) ((Fin n → Bool) × (Fin n → Bool)))
    (θ x : Fin n → Bool) :
    succ Φ (wNote θ x) (twoCopies (wNote θ x)) =
      ∑ z, Complex.normSq (∑ o₁, ∑ o₂, ∑ a,
        wNote θ x o₁ * wNote θ x o₂ * wNote θ x a * Φ.V ((o₁, o₂), z) a) := by
  unfold succ twoCopies
  apply Finset.sum_congr rfl; intro z _
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro o₁ _
  apply Finset.sum_congr rfl; intro o₂ _
  rw [star_mul', wNote_real, wNote_real, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  ring

lemma wb_total {n : ℕ} (Φ : Channel (Fin n → Bool) ((Fin n → Bool) × (Fin n → Bool)))
    (hΦ : Φ.IsValid) :
    ∑ z, ∑ o₁, ∑ o₂, ∑ a, Complex.normSq (Φ.V ((o₁, o₂), z) a) = (2 : ℝ) ^ n := by
  have h1 : ∀ a, ∑ q, Complex.normSq (Φ.V q a) = 1 := by
    intro a
    have := hΦ a a
    rw [if_pos rfl] at this
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← this]
    apply Finset.sum_congr rfl; intro q _
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have h2 : ∑ a, ∑ q, Complex.normSq (Φ.V q a) = (2 : ℝ) ^ n := by
    simp only [h1]; simp
  rw [← h2]; symm
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  rw [Fintype.sum_prod_type]

theorem wiesner_bound' {n : ℕ}
    (Φ : Channel (Fin n → Bool) ((Fin n → Bool) × (Fin n → Bool)))
    (hΦ : Φ.IsValid) : wiesnerAdv Φ ≤ (3 / 4 : ℝ) ^ n := by
  unfold wiesnerAdv avgR
  have hcard : (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) = 2 ^ n * 2 ^ n := by
    simp
  rw [hcard, Fintype.sum_prod_type]
  simp only [wb_succ]
  have hsum : ∑ θ : Fin n → Bool, ∑ x : Fin n → Bool, ∑ z, Complex.normSq (∑ o₁, ∑ o₂, ∑ a,
        wNote θ x o₁ * wNote θ x o₂ * wNote θ x a * Φ.V ((o₁, o₂), z) a) ≤
      (3 / 2 : ℝ) ^ n * 2 ^ n := by
    rw [← wb_total Φ hΦ, Finset.mul_sum]
    calc _ = ∑ z, ∑ θ : Fin n → Bool, ∑ x : Fin n → Bool, Complex.normSq (∑ o₁, ∑ o₂, ∑ a,
          wNote θ x o₁ * wNote θ x o₂ * wNote θ x a * Φ.V ((o₁, o₂), z) a) := by
          exact (Finset.sum_congr rfl (fun θ _ => Finset.sum_comm)).trans Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum (fun z _ => wb_key n (fun o₁ o₂ a => Φ.V ((o₁, o₂), z) a))
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  calc _ ≤ ((2 : ℝ) ^ n * 2 ^ n)⁻¹ * ((3 / 2 : ℝ) ^ n * 2 ^ n) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (3 / 4 : ℝ) ^ n := by
        have : (3 / 4 : ℝ) = 3 / 2 * 2⁻¹ := by norm_num
        rw [this, mul_pow, inv_pow]
        field_simp

end CityQMoney

open CityQMoney CityPRS in
theorem solution {n : ℕ} (Φ : Channel (Fin n → Bool) ((Fin n → Bool) × (Fin n → Bool)))
    (hΦ : Φ.IsValid) : wiesnerAdv Φ ≤ (3 / 4 : ℝ) ^ n :=
  wiesner_bound' Φ hΦ

#print axioms solution
