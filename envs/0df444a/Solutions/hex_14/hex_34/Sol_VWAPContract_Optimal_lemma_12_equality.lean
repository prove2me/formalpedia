-- Prove2me | solution 1 for VWAPContract.Optimal.lemma_12_equality
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:58.418819+00:00
-- url     : https://prove2.me/submissions/37a4004e-055e-4ab4-a81b-cccb821f37be

import Mathlib
import Definitions.hex_00.hex_24.Def_VWAPContract_Optimal_Model

set_option autoImplicit false
open Finset VWAPContract.Optimal

private lemma cross_gap_pos
    (h : ℝ → ℝ) (vol : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (hh : StrictMonoOn h (Set.Ici 0))
    (hvpos : ∀ x e, 0 ≤ x → 0 < e → 0 < vol x e)
    (hvform : ∀ x e, 0 < x → 0 < e → vol x e = x * V (x / e))
    (hV : StrictAntiOn V (Set.Ioi 0))
    (x₁ x₂ e₁ e₂ : ℝ) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hr : x₂ / e₂ < x₁ / e₁) :
    0 < (h (x₁ / e₁) - h (x₂ / e₂)) *
      (x₁ * vol x₂ e₂ - x₂ * vol x₁ e₁) := by
  have hx₁pos : 0 < x₁ :=
    (div_pos_iff_of_pos_right he₁).mp (lt_of_le_of_lt (div_nonneg hx₂ he₂.le) hr)
  have hhd : 0 < h (x₁ / e₁) - h (x₂ / e₂) :=
    sub_pos.mpr (hh (div_nonneg hx₂ he₂.le) (div_nonneg hx₁ he₁.le) hr)
  apply mul_pos hhd
  by_cases hz : x₂ = 0
  · simpa [hz] using mul_pos hx₁pos (hvpos 0 e₂ le_rfl he₂)
  · have hx₂pos : 0 < x₂ := lt_of_le_of_ne hx₂ (Ne.symm hz)
    have hvd : 0 < V (x₂ / e₂) - V (x₁ / e₁) :=
      sub_pos.mpr (hV (div_pos hx₂pos he₂) (div_pos hx₁pos he₁) hr)
    calc
      0 < (x₁ * x₂) * (V (x₂ / e₂) - V (x₁ / e₁)) :=
        mul_pos (mul_pos hx₁pos hx₂pos) hvd
      _ = x₁ * vol x₂ e₂ - x₂ * vol x₁ e₁ := by
        rw [hvform x₂ e₂ hx₂pos he₂, hvform x₁ e₁ hx₁pos he₁]
        ring

private lemma cross_gap_nonneg
    (h : ℝ → ℝ) (vol : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (hh : StrictMonoOn h (Set.Ici 0))
    (hvpos : ∀ x e, 0 ≤ x → 0 < e → 0 < vol x e)
    (hvform : ∀ x e, 0 < x → 0 < e → vol x e = x * V (x / e))
    (hV : StrictAntiOn V (Set.Ioi 0))
    (x₁ x₂ e₁ e₂ : ℝ) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) :
    0 ≤ (h (x₁ / e₁) - h (x₂ / e₂)) *
      (x₁ * vol x₂ e₂ - x₂ * vol x₁ e₁) := by
  rcases lt_trichotomy (x₁ / e₁) (x₂ / e₂) with hlt | heq | hgt
  · have hp := cross_gap_pos h vol V hh hvpos hvform hV
      x₂ x₁ e₂ e₁ hx₂ hx₁ he₂ he₁ hlt
    nlinarith
  · simp [heq]
  · exact (cross_gap_pos h vol V hh hvpos hvform hV
      x₁ x₂ e₁ e₂ hx₁ hx₂ he₁ he₂ hgt).le

private lemma double_gap {n : ℕ} (a x v : Fin n → ℝ) :
    (∑ i, ∑ j, (a i - a j) * (x i * v j - x j * v i)) =
      2 * ((∑ i, v i) * (∑ i, a i * x i) -
        (∑ i, x i) * (∑ i, a i * v i)) := by
  have hterm : ∀ i j, (a i - a j) * (x i * v j - x j * v i) =
      (a i * x i) * v j - (a i * v i) * x j -
        x i * (a j * v j) + v i * (a j * x j) := by
    intro i j
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem solution
    (h : ℝ → ℝ) (vol : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (hh : StrictMonoOn h (Set.Ici 0))
    (hvpos : ∀ x e, 0 ≤ x → 0 < e → 0 < vol x e)
    (hvform : ∀ x e, 0 < x → 0 < e → vol x e = x * V (x / e))
    (hV : StrictAntiOn V (Set.Ioi 0)) :
    ∀ (n : ℕ) (x e : Fin n → ℝ), IsSchedule x → (∀ t, 0 < e t) →
      ((∑ t, x t) * (∑ t, h (x t / e t) * vol (x t) (e t)) =
        (∑ t, vol (x t) (e t)) * (∑ t, h (x t / e t) * x t) ↔
        ∀ t, x t = xFB e t) := by
  intro n x e hx he
  cases n with
  | zero => simp [IsSchedule] at hx
  | succ n =>
    have hs : 0 < ∑ i, e i :=
      Finset.sum_pos (fun i _ => he i) Finset.univ_nonempty
    have hp : ∀ i j, 0 ≤ (h (x i / e i) - h (x j / e j)) *
        (x i * vol (x j) (e j) - x j * vol (x i) (e i)) :=
      fun i j => cross_gap_nonneg h vol V hh hvpos hvform hV
        (x i) (x j) (e i) (e j) (hx.1 i) (hx.1 j) (he i) (he j)
    constructor
    · intro hEq
      have hzsum : (∑ i, ∑ j, (h (x i / e i) - h (x j / e j)) *
          (x i * vol (x j) (e j) - x j * vol (x i) (e i))) = 0 := by
        rw [double_gap (fun i => h (x i / e i)) x (fun i => vol (x i) (e i))]
        rw [← hEq]
        ring
      have hz : ∀ i j, (h (x i / e i) - h (x j / e j)) *
          (x i * vol (x j) (e j) - x j * vol (x i) (e i)) = 0 := by
        intro i j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Finset.sum_nonneg (fun j _ => hp i j))).mp hzsum i (Finset.mem_univ i)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp i j)).mp hi j (Finset.mem_univ j)
      have hr : ∀ i j, x i / e i = x j / e j := by
        intro i j
        apply le_antisymm
        · by_contra! hlt
          have hpos := cross_gap_pos h vol V hh hvpos hvform hV
            (x i) (x j) (e i) (e j) (hx.1 i) (hx.1 j) (he i) (he j) hlt
          exact (ne_of_gt hpos) (hz i j)
        · by_contra! hlt
          have hpos := cross_gap_pos h vol V hh hvpos hvform hV
            (x j) (x i) (e j) (e i) (hx.1 j) (hx.1 i) (he j) (he i) hlt
          exact (ne_of_gt hpos) (hz j i)
      intro i
      have hform : ∀ j, x j = (x i / e i) * e j :=
        fun j => (div_eq_iff (he j).ne').mp (hr j i)
      have hm : (x i / e i) * (∑ j, e j) = 1 := by
        rw [Finset.mul_sum]
        simp_rw [← hform]
        exact hx.2
      have hratio : x i / e i = 1 / ∑ j, e j := (eq_div_iff hs.ne').mpr hm
      have hrep := (div_eq_iff (he i).ne').mp hratio
      dsimp [xFB]
      calc
        x i = (1 / ∑ j, e j) * e i := hrep
        _ = e i / ∑ j, e j := by ring
    · intro hfb
      have hratio : ∀ i, x i / e i = 1 / ∑ j, e j := by
        intro i
        rw [hfb i]
        dsimp [xFB]
        field_simp [(he i).ne']
      simp_rw [hratio]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
