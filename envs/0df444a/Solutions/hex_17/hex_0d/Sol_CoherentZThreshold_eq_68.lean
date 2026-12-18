-- Prove2me | solution 1 for CoherentZThreshold.eq_68
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:38:57.173105+00:00
-- url     : https://prove2.me/submissions/1cfaffc3-3759-49d5-8c68-6c29b6529996

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer
import Theorems.hex_29.hex_e4.Thm_CoherentZThreshold_eq_100
import Theorems.hex_67.hex_d5.Thm_CoherentZThreshold_proposition_9
import Theorems.hex_0c.hex_95.Thm_CoherentZThreshold_eq_112

open Matrix Filter Topology

open CoherentZThreshold

theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k)
    (r c : ℕ) (hr : 2 ≤ r) (hc : 1 ≤ c) (hC : C.IsQLDPC r c) (hk : 1 ≤ k)
    (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4)
    (δs : ℝ) (hδs : 0 < δs) (htan : ∀ j, |Real.tan (2 * θ j)| ≤ δs) (hδth : δs < deltaTh r c)
    (uhat : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n) (hML : IsMLDecoder C θ uhat)
    (he : IsRecoveryFor C uhat e) :
    1 - entFidelity (logicalChannel C θ e) ≤
      ((2 : ℝ) ^ k - 1) ^ 2 * (n : ℝ) * Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * (C.dZ : ℝ)) := by
  set Δ : ℝ := (c : ℝ) * ((r : ℝ) - 1) with hΔdef
  have hr1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hΔ : 1 ≤ Δ := by nlinarith
  have hdeg : ∀ j, (degree C.HX j : ℝ) ≤ Δ := by
    intro j
    have h := eq_112 C r c hC j
    have h' : ((degree C.HX j : ℕ) : ℝ) ≤ ((c * (r - 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h'
    exact h'
  set δth := deltaTh r c with hδthdef
  have hδth_pos : 0 < δth := hδs.trans hδth
  set b : ℝ := 1 / 2 * Real.log (δth / δs) with hbdef
  have hratio : 1 < δth / δs := by rw [lt_div_iff₀ hδs]; linarith
  have hb : 0 < b := by
    have := Real.log_pos hratio
    rw [hbdef]; positivity
  -- the activity bound
  have hdm_le : deltaMax θ ≤ δs := by
    unfold deltaMax
    exact Real.iSup_le (fun j => htan j) hδs.le
  have hdm_nonneg : 0 ≤ deltaMax θ := by
    unfold deltaMax
    exact Real.iSup_nonneg (fun j => abs_nonneg _)
  have hexpb : Real.exp b = Real.sqrt (δth / δs) := by
    rw [hbdef, Real.sqrt_eq_rpow, ← Real.exp_log (by positivity : 0 < δth / δs), ← Real.exp_mul,
      Real.exp_log (by positivity : 0 < δth / δs)]
    · congr 1; ring
  have hthr : Real.exp 1 * δth = 1 / ((Real.exp 1 + 1) * Δ + 1) := by
    rw [hδthdef]; unfold deltaTh
    have : 0 < Real.exp 1 := Real.exp_pos 1
    have : 0 < (Real.exp 1 + 1) * Δ + 1 := by positivity
    field_simp
    rw [hΔdef]; ring
  have hx : xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1) := by
    unfold xb
    rw [← hthr, Real.exp_add, hexpb]
    have hsq : δs * Real.sqrt (δth / δs) < δth := by
      have h1 : δs * Real.sqrt (δth / δs) = Real.sqrt (δs * δth) := by
        rw [show δs * δth = δs ^ 2 * (δth / δs) by field_simp]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδs.le]
      rw [h1]
      rw [show δth = Real.sqrt (δth ^ 2) from (Real.sqrt_sq hδth_pos.le).symm]
      apply Real.sqrt_lt_sqrt (by positivity)
      rw [Real.sqrt_sq hδth_pos.le]
      nlinarith
    have he1 : 0 < Real.exp 1 := Real.exp_pos 1
    calc deltaMax θ * (Real.sqrt (δth / δs) * Real.exp 1) ≤ δs * (Real.sqrt (δth / δs) * Real.exp 1) :=
          mul_le_mul_of_nonneg_right hdm_le (by positivity)
      _ = Real.exp 1 * (δs * Real.sqrt (δth / δs)) := by ring
      _ < Real.exp 1 * δth := mul_lt_mul_of_pos_left hsq he1
  -- Proposition 9 and Eq. (100)
  have h9 := proposition_9 C hk θ hθ Δ hΔ hdeg b hb hx
  have h100 := eq_100 C θ hθ uhat e hML he
  set x := xb θ b with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; unfold xb; positivity
  have hden : 0 < 1 - Real.exp 1 * Δ * x := by
    have : Real.exp 1 * Δ * x < 1 := by
      have h1 : x * ((Real.exp 1 + 1) * Δ + 1) < 1 := by
        rw [← lt_div_iff₀ (by positivity)]; exact hx
      nlinarith [Real.exp_pos 1]
    linarith
  have hmax : max (Real.exp (2 * x / (1 - Real.exp 1 * Δ * x)) - 1) 2 = 2 := by
    apply max_eq_right
    have h1 : 2 * x / (1 - Real.exp 1 * Δ * x) ≤ 1 := by
      rw [div_le_one hden]
      have h2 : x * ((Real.exp 1 + 1) * Δ + 1) < 1 := by
        rw [← lt_div_iff₀ (by positivity)]; exact hx
      nlinarith [Real.exp_pos 1]
    have h3 : Real.exp (2 * x / (1 - Real.exp 1 * Δ * x)) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
    have h4 : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hsup : (⨆ p : F2Vec k × F2Vec k, fourierOneNorm (gConv C θ p.1 (p.1 + p.2) - gAve C θ p.2)) ≤
      (1 - ((2 : ℝ) ^ k)⁻¹) * 2 * (n : ℝ) * Real.exp (-b * (C.dZ : ℝ)) := by
    apply ciSup_le
    intro p
    have := h9 p.1 p.2
    rw [hmax] at this
    exact this
  have hchoose : (((2 ^ k).choose 2 : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have hch0 : (0 : ℝ) ≤ (((2 ^ k).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc 1 - entFidelity (logicalChannel C θ e)
      ≤ (((2 ^ k).choose 2 : ℕ) : ℝ) *
          ⨆ p : F2Vec k × F2Vec k, fourierOneNorm (gConv C θ p.1 (p.1 + p.2) - gAve C θ p.2) := h100
    _ ≤ (((2 ^ k).choose 2 : ℕ) : ℝ) * ((1 - ((2 : ℝ) ^ k)⁻¹) * 2 * (n : ℝ) * Real.exp (-b * (C.dZ : ℝ))) :=
        mul_le_mul_of_nonneg_left hsup hch0
    _ = ((2 : ℝ) ^ k - 1) ^ 2 * (n : ℝ) * Real.exp (-(1 / 2 * Real.log (δth / δs)) * (C.dZ : ℝ)) := by
        rw [hchoose, hbdef]
        have h2k : (0 : ℝ) < 2 ^ k := by positivity
        field_simp
