-- Prove2me | solution 1 for SATotalCoeffLB.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:00:29.336034+00:00
-- url     : https://prove2.me/submissions/24d01943-92d3-4e28-9755-b72fd8562344

import Mathlib
import Definitions.hex_9c.hex_d0.Def_SATotalCoeffLB_phaseExp
import Definitions.hex_e4.hex_c7.Def_SATotalCoeffLB_qrank

open Matrix

namespace SATotalCoeffLB
namespace ForkA18

noncomputable def sgn (a : ZMod 2) : ℝ := (-1 : ℝ) ^ a.val

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_one : sgn 1 = -1 := by simp [sgn, ZMod.val_one]

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  simp only [sgn, ZMod.val_add]
  rw [← neg_one_pow_eq_pow_mod_two, pow_add]

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rw [← sgn_add, CharTwo.add_self_eq_zero, sgn_zero]

lemma sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

lemma zmod2_eq_one_of_ne {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

lemma charSum {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ZMod 2) :
    ∑ x : ι → ZMod 2, sgn (∑ i, c i * x i) =
      if c = 0 then (2 : ℝ) ^ (Fintype.card ι) else 0 := by
  split_ifs with hc
  · subst hc
    simp [sgn_zero, ZMod.card]
  · obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    have hj1 : c j = 1 := zmod2_eq_one_of_ne hj
    set F : (ι → ZMod 2) → ℝ := fun x => sgn (∑ i, c i * x i) with hF
    set v : ι → ZMod 2 := Pi.single j (1 : ZMod 2) with hv
    set S := ∑ x : ι → ZMod 2, F x with hS
    have h1 : S = ∑ x : ι → ZMod 2, F (x + v) :=
      (Equiv.sum_comp (Equiv.addRight v) F).symm
    have h2 : ∀ x : ι → ZMod 2, F (x + v) = - F x := by
      intro x
      simp only [hF]
      have : ∑ i, c i * ((x + v) i) = ∑ i, c i * x i + 1 := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp [hv, hj1]
        · intro b _ hb; simp [hv, hb]
        · simp
      rw [this, sgn_add, sgn_one]; ring
    have h3 : S = -S := by
      calc S = ∑ x : ι → ZMod 2, F (x + v) := h1
        _ = -S := by simp only [h2, Finset.sum_neg_distrib, hS]
    linarith

/-- The polarization identity. -/
lemma eval_add (n : ℕ) (b : QForm n) (x z : Fin n → ZMod 2) :
    b.eval (x + z) = b.eval x + b.eval z + ∑ i, x i * (polar b *ᵥ z) i := by
  classical
  let bb : Fin n × Fin n → ZMod 2 := fun p => if h : p.1 < p.2 then b ⟨p, h⟩ else 0
  have hbb : ∀ e : Pair n, b e = bb e.1 := by
    intro e; simp [bb, e.2]
  have hpol : ∀ i j, polar b i j = bb (i, j) + bb (j, i) := by
    intro i j
    simp only [polar, bb]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h; simp
    · simp [h, not_lt.2 h.le]
  have key : ∀ G : Fin n × Fin n → ZMod 2,
      ∑ e : Pair n, b e * G e.1 = ∑ p : Fin n × Fin n, bb p * G p := by
    intro G
    simp_rw [hbb]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
      (by intro p; simp) (fun p => bb p * G p)]
    rw [Finset.sum_filter_of_ne]
    intro p _ hp
    by_contra h
    apply hp
    simp [bb, h]
  simp only [QForm.eval, mul_assoc]
  rw [key (fun p => (x + z) p.1 * (x + z) p.2), key (fun p => x p.1 * x p.2),
    key (fun p => z p.1 * z p.2)]
  have cross : ∑ i, x i * (polar b *ᵥ z) i =
      ∑ p : Fin n × Fin n, bb p * (x p.1 * z p.2 + z p.1 * x p.2) := by
    simp only [Matrix.mulVec, dotProduct, hpol, Finset.mul_sum]
    rw [← Finset.sum_product']
    simp only [Finset.univ_product_univ]
    have hsw : ∑ p : Fin n × Fin n, x p.1 * (bb (p.2, p.1) * z p.2) =
        ∑ p : Fin n × Fin n, bb p * (z p.1 * x p.2) := by
      rw [← (Equiv.prodComm (Fin n) (Fin n)).sum_comp]
      apply Finset.sum_congr rfl; intro p _; simp [Equiv.prodComm]; ring
    simp only [add_mul, mul_add, Finset.sum_add_distrib, hsw]
    congr 1
    apply Finset.sum_congr rfl; intro p _; ring
  rw [cross, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  simp only [Pi.add_apply]; ring

lemma card_ker (n : ℕ) (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ((Finset.univ.filter (fun z : Fin n → ZMod 2 => B *ᵥ z = 0)).card : ℝ) =
      (2 : ℝ) ^ ((n : ℝ) - B.rank) := by
  classical
  have h1 : (Finset.univ.filter (fun z : Fin n → ZMod 2 => B *ᵥ z = 0)).card =
      Fintype.card (LinearMap.ker B.mulVecLin) := by
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun z => by simp [LinearMap.mem_ker])
  have h2 : Fintype.card (LinearMap.ker B.mulVecLin) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have h3 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fin_fun] at h3
  have hr : B.rank = Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) := rfl
  rw [h1, h2]
  have : Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) = n - B.rank := by omega
  rw [this, Nat.cast_pow, ← Real.rpow_natCast]
  push_cast
  rw [Nat.cast_sub (by omega)]

end ForkA18

end SATotalCoeffLB

open SATotalCoeffLB SATotalCoeffLB.ForkA18 in
theorem solution (n : ℕ) (b : QForm n) (α : Fin n → ZMod 2) :
    |phaseExp α b| ≤ (2 : ℝ) ^ (-((qrank b : ℝ) / 2)) := by
  classical
  set B := polar b with hB
  let f : (Fin n → ZMod 2) → ℝ := fun x => sgn (dotProduct α x + b.eval x)
  have hpe : phaseExp α b = ((2 : ℝ) ^ n)⁻¹ * ∑ x, f x := rfl
  set S := ∑ x, f x with hS
  -- S^2 computation
  have hsq : S ^ 2 = ∑ z : Fin n → ZMod 2,
      sgn (dotProduct α z + b.eval z) * ∑ x : Fin n → ZMod 2, sgn (∑ i, (B *ᵥ z) i * x i) := by
    rw [sq, hS, Finset.sum_mul_sum]
    have : ∀ x : Fin n → ZMod 2, ∑ y, f x * f y = ∑ z, f x * f (x + z) := by
      intro x
      exact (Equiv.sum_comp (Equiv.addLeft x) (fun y => f x * f y)).symm
    simp_rw [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    have hc : ∑ i, (B *ᵥ z) i * x i = ∑ i, x i * (polar b *ᵥ z) i := by
      rw [hB]; apply Finset.sum_congr rfl; intro i _; ring
    simp only [f]
    rw [eval_add, dotProduct_add, hc]
    set P := dotProduct α x + b.eval x
    set Q := dotProduct α z + b.eval z
    set R := ∑ i, x i * (polar b *ᵥ z) i
    have e1 : dotProduct α x + dotProduct α z + (b.eval x + b.eval z + R) = P + (Q + R) := by
      simp only [P, Q]; ring
    rw [e1, sgn_add P, sgn_add Q]
    have := sgn_mul_self P
    linear_combination (sgn Q * sgn R) * this
  have hsgn : ∀ a : ZMod 2, |sgn a| = 1 := by
    intro a; fin_cases a <;> simp [sgn]
  have hle : S ^ 2 ≤ (2 : ℝ) ^ n *
      ((Finset.univ.filter (fun z : Fin n → ZMod 2 => B *ᵥ z = 0)).card : ℝ) := by
    rw [hsq]
    simp_rw [charSum]
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro z _
    simp only [Fintype.card_fin]
    split_ifs with h
    · have := hsgn (dotProduct α z + b.eval z)
      have h' := le_abs_self (sgn (dotProduct α z + b.eval z))
      push_cast
      nlinarith [pow_pos (two_pos : (0:ℝ) < 2) n]
    · simp
  rw [card_ker] at hle
  have hr : (qrank b : ℝ) = (B.rank : ℝ) := rfl
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hpe2 : (phaseExp α b) ^ 2 ≤ ((2 : ℝ) ^ (-((qrank b : ℝ) / 2))) ^ 2 := by
    have hR : ((2 : ℝ) ^ (-((qrank b : ℝ) / 2))) ^ 2 = ((2 : ℝ) ^ (B.rank : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num), hr]
      congr 1; push_cast; ring
    rw [hR, hpe]
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast] at hle
    have hrp : (0 : ℝ) < (2 : ℝ) ^ (B.rank : ℝ) := by positivity
    have e : (((2 : ℝ) ^ n)⁻¹ * S) ^ 2 = S ^ 2 / ((2 : ℝ) ^ n) ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    calc S ^ 2 ≤ 2 ^ n * (2 ^ n / 2 ^ (B.rank : ℝ)) := hle
      _ = ((2 : ℝ) ^ (B.rank : ℝ))⁻¹ * ((2 : ℝ) ^ n) ^ 2 := by
        field_simp
  exact abs_le_of_sq_le_sq hpe2 (by positivity)
