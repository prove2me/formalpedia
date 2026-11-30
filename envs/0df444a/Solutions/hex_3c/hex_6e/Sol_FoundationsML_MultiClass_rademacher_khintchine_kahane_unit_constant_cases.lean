-- Prove2me | solution 1 for FoundationsML.MultiClass.rademacher_khintchine_kahane_unit_constant_cases
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:01:58.946576+00:00
-- url     : https://prove2.me/submissions/148103f6-2819-40cc-9958-0366c6cf0560

import Mathlib

open Finset

namespace KKAux

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma rad_cov {I : Type} [Fintype I] [DecidableEq I] (a b : I) :
    ∑ ε : I → Bool, sgn (ε a) * sgn (ε b) = if a = b then (2 : ℝ) ^ Fintype.card I else 0 := by
  split_ifs with hab
  · subst hab
    simp [sgn_sq, Fintype.card_fun, Fintype.card_bool]
  · let fl : (I → Bool) ≃ (I → Bool) :=
      { toFun := fun ε => Function.update ε a (!(ε a))
        invFun := fun ε => Function.update ε a (!(ε a))
        left_inv := fun ε => by funext k; by_cases hk : k = a <;> simp [Function.update, hk]
        right_inv := fun ε => by funext k; by_cases hk : k = a <;> simp [Function.update, hk] }
    have h := fl.sum_comp (fun ε => sgn (ε a) * sgn (ε b))
    have hneg : ∀ ε : I → Bool, sgn ((fl ε) a) * sgn ((fl ε) b) = -(sgn (ε a) * sgn (ε b)) := by
      intro ε
      have hb : (fl ε) b = ε b := by simp [fl, Function.update, Ne.symm hab]
      have ha : (fl ε) a = !(ε a) := by simp [fl]
      rw [ha, hb]; cases ε a <;> cases ε b <;> simp [sgn]
    simp only [hneg, sum_neg_distrib] at h
    linarith

lemma rad_iso {I H : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : Finset I)
    (y : I → H) :
    ∑ ε : I → Bool, ‖∑ a ∈ A, sgn (ε a) • y a‖ ^ 2 =
      (2 : ℝ) ^ Fintype.card I * ∑ a ∈ A, ‖y a‖ ^ 2 := by
  have e : ∀ ε : I → Bool, ‖∑ a ∈ A, sgn (ε a) • y a‖ ^ 2 =
      ∑ a ∈ A, ∑ b ∈ A, (sgn (ε a) * sgn (ε b)) * inner ℝ (y a) (y b) := by
    intro ε
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [e]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (I → Bool))) (t := A)]
  simp_rw [← sum_mul, rad_cov, ite_mul, zero_mul]
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_ite_eq A a, if_pos ha, real_inner_self_eq_norm_sq]


end KKAux

open KKAux

theorem solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (v : Fin n → H) (p : ℝ) (hp : 1 ≤ p) :
    let M : ℝ := ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool,
      ‖∑ i, (if ε i then (1 : ℝ) else -1) • v i‖ ^ p) ^ (1 / p)
    (p ≤ 2 → M ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2)) ∧ (2 ≤ p → Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ M) := by
  intro M
  have hsg : ∀ b : Bool, (if b then (1 : ℝ) else -1) = sgn b := fun _ => rfl
  simp only [M, hsg]
  have hp0 : 0 < p := by linarith
  set X : (Fin n → Bool) → ℝ := fun ε => ‖∑ i, sgn (ε i) • v i‖ with hX
  have hX0 : ∀ ε, 0 ≤ X ε := fun ε => norm_nonneg _
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hcard : ((univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by simp [Fintype.card_bool]
  set w : (Fin n → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ n with hw
  have hw0 : ∀ ε ∈ (univ : Finset (Fin n → Bool)), 0 ≤ w ε := fun _ _ => by positivity
  have hw1 : ∑ ε : Fin n → Bool, w ε = 1 := by
    simp only [w, sum_const, nsmul_eq_mul, hcard]; field_simp
  have hiso : ∑ ε : Fin n → Bool, w ε * X ε ^ (2 : ℝ) = ∑ i, ‖v i‖ ^ 2 := by
    have h := rad_iso (univ : Finset (Fin n)) v
    simp only [Fintype.card_fin] at h
    simp only [w, X, Real.rpow_two, ← mul_sum, h]; field_simp
  have hav : ∀ q : ℝ, (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, X ε ^ q = ∑ ε, w ε * X ε ^ q := by
    intro q; rw [mul_sum]
  have hS0 : 0 ≤ ∑ i, ‖v i‖ ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  refine ⟨fun hp2 => ?_, fun hp2 => ?_⟩
  · rw [hav p]
    -- Jensen with exponent 2/p ≥ 1 applied to X^p
    have hr : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow univ w (fun ε => X ε ^ p) hw0 hw1
      (fun ε _ => Real.rpow_nonneg (hX0 ε) _) hr
    have e : ∀ ε, (X ε ^ p) ^ (2 / p) = X ε ^ (2 : ℝ) := fun ε => by
      rw [← Real.rpow_mul (hX0 ε)]; congr 1; field_simp
    simp only [e, hiso] at hJ
    have hA0 : 0 ≤ ∑ ε, w ε * X ε ^ p :=
      sum_nonneg fun ε _ => mul_nonneg (hw0 ε (mem_univ _)) (Real.rpow_nonneg (hX0 ε) _)
    rw [Real.sqrt_eq_rpow]
    calc (∑ ε, w ε * X ε ^ p) ^ (1 / p) = ((∑ ε, w ε * X ε ^ p) ^ (2 / p)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hA0]; congr 1; field_simp
      _ ≤ (∑ i, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hJ (by norm_num)
  · rw [hav p]
    have hr : 1 ≤ p / 2 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow univ w (fun ε => X ε ^ (2 : ℝ)) hw0 hw1
      (fun ε _ => Real.rpow_nonneg (hX0 ε) _) hr
    have e : ∀ ε, (X ε ^ (2 : ℝ)) ^ (p / 2) = X ε ^ p := fun ε => by
      rw [← Real.rpow_mul (hX0 ε)]; congr 1; field_simp
    simp only [e, hiso] at hJ
    rw [Real.sqrt_eq_rpow]
    calc (∑ i, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) = ((∑ i, ‖v i‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
          rw [← Real.rpow_mul hS0]; congr 1; field_simp
      _ ≤ (∑ ε, w ε * X ε ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) hJ (by positivity)
