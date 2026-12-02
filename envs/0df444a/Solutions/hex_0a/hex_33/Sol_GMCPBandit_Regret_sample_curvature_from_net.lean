-- Prove2me | solution 1 for GMCPBandit.Regret.sample_curvature_from_net
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:40:37.343494+00:00
-- url     : https://prove2.me/submissions/df7611d5-0da4-4d23-b084-f73d87e6d758

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory
namespace GMCPBandit.Regret

private lemma l1_split' {d : ℕ} (S : Finset (Fin d)) (u : Fin d → ℝ) :
    l1 u = l1 (restrictTo S u) + l1 (restrictTo Sᶜ u) := by
  classical
  unfold l1 restrictTo
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : j ∈ S <;> simp [h]

private lemma quad_le_l1' {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (m : ℝ)
    (hM : ∀ i j, |M i j| ≤ m) : |u ⬝ᵥ M.mulVec u| ≤ m * l1 u ^ 2 := by
  unfold dotProduct Matrix.mulVec dotProduct l1
  calc |∑ i, u i * ∑ j, M i j * u j| ≤ ∑ i, |u i * ∑ j, M i j * u j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |u i| * ∑ j, m * |u j| := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _)
    _ = m * (∑ i, |u i|) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.mul_sum]; ring


private lemma abs_dot_le' {d : ℕ} (x v : Fin d → ℝ) (xmax : ℝ) (hx : ∀ j, |x j| ≤ xmax) :
    |x ⬝ᵥ v| ≤ xmax * l1 v := by
  unfold dotProduct l1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)

private lemma quad_expand' {d n : ℕ} (x : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ (Matrix.of (fun i l => (∑ j, c j * x j i * x j l) / n)).mulVec u =
      (∑ j, c j * (x j ⬝ᵥ u) ^ 2) / n := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.mul_sum,
    Finset.sum_div, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d n : ℕ} (hn : 0 < n) (D : Fin n → (Fin d → ℝ) × ℝ)
    (U : Set (Fin d → ℝ)) (F2 : ℝ → ℝ → ℝ) (S : Finset (Fin d)) (N : Finset (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (xmax b L η δ κ' : ℝ)
    (hxmax : 0 ≤ xmax) (hL : 0 ≤ L) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hx : ∀ j i, |(D j).1 i| ≤ xmax)
    (hF2 : ∀ j t, 0 ≤ F2 (D j).2 t)
    (hLip : ∀ j t₁ t₂, |t₁| ≤ xmax * b → |t₂| ≤ xmax * b →
      |F2 (D j).2 t₁ - F2 (D j).2 t₂| ≤ L * |t₁ - t₂|)
    (hN : ∀ ξ' ∈ N, l1 ξ' ≤ b)
    (hnet : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∃ ξ' ∈ N, l1 (ξ - ξ') ≤ η)
    (hdev : ∀ ξ' ∈ N, ∀ i l, |(∑ j, U.indicator (fun _ => (1 : ℝ)) (D j).1 *
        F2 (D j).2 ((D j).1 ⬝ᵥ ξ') * (D j).1 i * (D j).1 l) / n - M ξ' i l| ≤ δ)
    (hRE : ∀ ξ' ∈ N, ∀ u : Fin d → ℝ, l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      κ' * l1 (restrictTo S u) ^ 2 ≤ u ⬝ᵥ (M ξ').mulVec u) :
    ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      (κ' - 16 * δ - 16 * L * η * xmax ^ 3) * l1 (restrictTo S u) ^ 2 ≤
        (∑ j, F2 (D j).2 ((D j).1 ⬝ᵥ ξ) * ((D j).1 ⬝ᵥ u) ^ 2) / n := by
  intro ξ hξ u hu
  obtain ⟨ξ', hξ'N, hd⟩ := hnet ξ hξ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set w : Fin n → ℝ := fun j => U.indicator (fun _ => (1 : ℝ)) (D j).1 with hw
  have hw01 : ∀ j, 0 ≤ w j ∧ w j ≤ 1 := by
    intro j; simp only [hw]; by_cases h : (D j).1 ∈ U <;> simp [h]
  have hl1u : 0 ≤ l1 u := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hul : l1 u ≤ 4 * l1 (restrictTo S u) := by rw [l1_split' S u]; linarith
  have hu2 : l1 u ^ 2 ≤ 16 * l1 (restrictTo S u) ^ 2 := by nlinarith
  -- Step A, B: termwise lower bound
  have hterm : ∀ j, w j * F2 (D j).2 ((D j).1 ⬝ᵥ ξ') * ((D j).1 ⬝ᵥ u) ^ 2 -
      L * η * xmax ^ 3 * l1 u ^ 2 ≤ F2 (D j).2 ((D j).1 ⬝ᵥ ξ) * ((D j).1 ⬝ᵥ u) ^ 2 := by
    intro j
    have hxj := hx j
    have h1 : |(D j).1 ⬝ᵥ ξ| ≤ xmax * b := (abs_dot_le' _ ξ xmax hxj).trans
      (mul_le_mul_of_nonneg_left hξ hxmax)
    have h2 : |(D j).1 ⬝ᵥ ξ'| ≤ xmax * b := (abs_dot_le' _ ξ' xmax hxj).trans
      (mul_le_mul_of_nonneg_left (hN ξ' hξ'N) hxmax)
    have h3 : |(D j).1 ⬝ᵥ ξ - (D j).1 ⬝ᵥ ξ'| ≤ xmax * η := by
      rw [← dotProduct_sub]
      exact (abs_dot_le' _ _ xmax hxj).trans (mul_le_mul_of_nonneg_left hd hxmax)
    have hlip := hLip j _ _ h1 h2
    have hxu : ((D j).1 ⬝ᵥ u) ^ 2 ≤ xmax ^ 2 * l1 u ^ 2 := by
      have := abs_dot_le' _ u xmax hxj
      have h0 : 0 ≤ |(D j).1 ⬝ᵥ u| := abs_nonneg _
      calc ((D j).1 ⬝ᵥ u) ^ 2 = |(D j).1 ⬝ᵥ u| ^ 2 := (sq_abs _).symm
        _ ≤ (xmax * l1 u) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = xmax ^ 2 * l1 u ^ 2 := by ring
    have hF := hF2 j ((D j).1 ⬝ᵥ ξ)
    have hdiff : |F2 (D j).2 ((D j).1 ⬝ᵥ ξ) - F2 (D j).2 ((D j).1 ⬝ᵥ ξ')| ≤ L * (xmax * η) :=
      hlip.trans (mul_le_mul_of_nonneg_left h3 hL)
    have hsq : 0 ≤ ((D j).1 ⬝ᵥ u) ^ 2 := sq_nonneg _
    have hA : F2 (D j).2 ((D j).1 ⬝ᵥ ξ') ≤ F2 (D j).2 ((D j).1 ⬝ᵥ ξ) + L * (xmax * η) := by
      have := (abs_le.mp hdiff).1; linarith
    have hwF : w j * F2 (D j).2 ((D j).1 ⬝ᵥ ξ') ≤ F2 (D j).2 ((D j).1 ⬝ᵥ ξ') :=
      mul_le_of_le_one_left (hF2 j _) (hw01 j).2
    have hB : w j * F2 (D j).2 ((D j).1 ⬝ᵥ ξ') * ((D j).1 ⬝ᵥ u) ^ 2 ≤
        (F2 (D j).2 ((D j).1 ⬝ᵥ ξ) + L * (xmax * η)) * ((D j).1 ⬝ᵥ u) ^ 2 :=
      mul_le_mul_of_nonneg_right (hwF.trans hA) hsq
    have hC : L * (xmax * η) * ((D j).1 ⬝ᵥ u) ^ 2 ≤ L * η * xmax ^ 3 * l1 u ^ 2 := by
      have := mul_le_mul_of_nonneg_left hxu (by positivity : 0 ≤ L * (xmax * η))
      nlinarith
    nlinarith
  have hsum : (∑ j, w j * F2 (D j).2 ((D j).1 ⬝ᵥ ξ') * ((D j).1 ⬝ᵥ u) ^ 2) / n -
      L * η * xmax ^ 3 * l1 u ^ 2 ≤ (∑ j, F2 (D j).2 ((D j).1 ⬝ᵥ ξ) * ((D j).1 ⬝ᵥ u) ^ 2) / n := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    rw [div_sub' hnpos.ne', div_le_div_iff_of_pos_right hnpos]
    linarith
  -- Step C, D: the quadratic form of the restricted sample Hessian
  set Hh : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i l =>
    (∑ j, (w j * F2 (D j).2 ((D j).1 ⬝ᵥ ξ')) * (D j).1 i * (D j).1 l) / n) with hHh
  have hquad : u ⬝ᵥ Hh.mulVec u =
      (∑ j, w j * F2 (D j).2 ((D j).1 ⬝ᵥ ξ') * ((D j).1 ⬝ᵥ u) ^ 2) / n :=
    quad_expand' (fun j => (D j).1) (fun j => w j * F2 (D j).2 ((D j).1 ⬝ᵥ ξ')) u
  have hdevm : ∀ i l, |(Hh - M ξ') i l| ≤ δ := by
    intro i l
    simp only [Matrix.sub_apply, hHh, Matrix.of_apply, hw]
    exact hdev ξ' hξ'N i l
  have hq := quad_le_l1' (Hh - M ξ') u δ hdevm
  have hsplit : u ⬝ᵥ Hh.mulVec u = u ⬝ᵥ (M ξ').mulVec u + u ⬝ᵥ (Hh - M ξ').mulVec u := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  have hre := hRE ξ' hξ'N u hu
  have hqa := (abs_le.mp hq).1
  have h16 : δ * l1 u ^ 2 ≤ 16 * δ * l1 (restrictTo S u) ^ 2 := by nlinarith
  have h16' : L * η * xmax ^ 3 * l1 u ^ 2 ≤ 16 * (L * η * xmax ^ 3) * l1 (restrictTo S u) ^ 2 := by
    have : 0 ≤ L * η * xmax ^ 3 := by positivity
    nlinarith
  nlinarith

