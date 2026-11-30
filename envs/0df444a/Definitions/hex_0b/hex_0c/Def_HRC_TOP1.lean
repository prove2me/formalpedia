-- Prove2me | Definitions.hex_0b.hex_0c.Def_HRC_TOP1
-- name    : HRC_TOP1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:49:20.0386+00:00
-- url     : https://prove2.me/theorems/0b0c5ed8-0d38-5e65-b5a4-203e07f0898b
-- title:
--   Hypergraph recovery library, part TOP1 (TOP)
-- statement:
--   Part `HRC_TOP1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.TOP.Budget`: TOP / Budget — natural-number size proxies versus the real budgets of `SketchGuarantee`
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_64.hex_89.Def_HypRecov_SketchGuarantee

section
namespace HypRecov.TOP
def sz (w m : ℕ) : ℕ := Nat.size w + Nat.size m + 1
theorem size_le_logb (x : ℕ) (hx : 1 ≤ x) : (Nat.size x : ℝ) ≤ Real.logb 2 x + 1 := by
  have hs : 1 ≤ Nat.size x := Nat.lt_size.2 (by simpa using hx)
  have h1 : 2 ^ (Nat.size x - 1) ≤ x := Nat.lt_size.1 (by omega)
  have h2 : Nat.size x - 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) h1
  have h3 := Real.natLog_le_logb x 2
  have h4 : ((Nat.size x - 1 : ℕ) : ℝ) ≤ (Nat.log 2 x : ℝ) := by exact_mod_cast h2
  push_cast at h3
  have h5 : ((Nat.size x - 1 : ℕ) : ℝ) = (Nat.size x : ℝ) - 1 := by
    rw [Nat.cast_sub hs]; simp
  linarith
theorem logb_inv_gt_two {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) : 2 < Real.logb 2 (1 / η) := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
  rw [lt_div_iff₀ hη]
  norm_num
  linarith
theorem size_ceil_le {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) :
    (Nat.size ⌈1 / η⌉₊ : ℝ) ≤ Real.logb 2 (1 / η) + 2 := by
  have hinv : 4 < 1 / η := by rw [lt_div_iff₀ hη]; linarith
  have hm1 : 1 ≤ ⌈1 / η⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
  have h1 := size_le_logb _ hm1
  have hc : (⌈1 / η⌉₊ : ℝ) ≤ 2 * (1 / η) := by
    have := Nat.ceil_lt_add_one (a := 1 / η) (by linarith)
    linarith
  have h2 : Real.logb 2 (⌈1 / η⌉₊ : ℝ) ≤ Real.logb 2 (2 * (1 / η)) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm1) hc
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h2
  linarith
theorem sz_le_space {w : ℕ} (hw : 1 ≤ w) {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) :
    (sz w ⌈1 / η⌉₊ : ℝ) ≤ 2 * (1 + Real.logb 2 (w / η)) := by
  have h1 := size_le_logb w hw
  have h2 := size_ceil_le hη hη4
  have h3 := logb_inv_gt_two hη hη4
  have h4 : 0 ≤ Real.logb 2 (w : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hw)
  have e : Real.logb 2 ((w : ℝ) / η) = Real.logb 2 w + Real.logb 2 (1 / η) := by
    rw [div_eq_mul_one_div, Real.logb_mul (by positivity) (by positivity)]
  rw [e]
  simp only [sz]; push_cast
  linarith
theorem sz_le_time {w : ℕ} (hw : 1 ≤ w) {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) :
    (sz w ⌈1 / η⌉₊ : ℝ) ≤ 5 * (w * (1 + Real.logb 2 (1 / η))) := by
  have h1 : (Nat.size w : ℝ) ≤ w := by
    exact_mod_cast Nat.size_le.2 Nat.lt_two_pow_self
  have h2 := size_ceil_le hη hη4
  have h3 := logb_inv_gt_two hη hη4
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  simp only [sz]; push_cast
  nlinarith
theorem one_le_L {w : ℕ} (hw : 1 ≤ w) {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) :
    1 ≤ 1 + Real.logb 2 ((w : ℝ) / η) := by
  have h3 := logb_inv_gt_two hη hη4
  have h4 : 0 ≤ Real.logb 2 (w : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hw)
  have e : Real.logb 2 ((w : ℝ) / η) = Real.logb 2 w + Real.logb 2 (1 / η) := by
    rw [div_eq_mul_one_div, Real.logb_mul (by positivity) (by positivity)]
  rw [e]; linarith
theorem space_ok {w : ℕ} (hw : 1 ≤ w) {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) (K e x : ℕ)
    (hx : x ≤ K * w * sz w ⌈1 / η⌉₊ ^ e) : x ≤ spaceBudget (K * 2 ^ e) e w η := by
  unfold spaceBudget
  apply Nat.le_floor
  have hS := sz_le_space hw hη hη4
  have hS0 : (0 : ℝ) ≤ sz w ⌈1 / η⌉₊ := by positivity
  have hx' : (x : ℝ) ≤ K * w * (sz w ⌈1 / η⌉₊ : ℝ) ^ e := by exact_mod_cast hx
  calc (x : ℝ) ≤ K * w * (sz w ⌈1 / η⌉₊ : ℝ) ^ e := hx'
    _ ≤ K * w * (2 * (1 + Real.logb 2 (w / η))) ^ e := by
        gcongr
    _ = ((K * 2 ^ e : ℕ) : ℝ) * w * (1 + Real.logb 2 (w / η)) ^ e := by
        rw [mul_pow]; push_cast; ring
theorem time_ok {w : ℕ} (hw : 1 ≤ w) {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) (K e x ℓ : ℕ)
    (hx : x ≤ K * (w * sz w ⌈1 / η⌉₊ * (1 + ℓ)) ^ e) :
    x ≤ timeBudget (K * 5 ^ e) (2 * e) w η ℓ := by
  unfold timeBudget
  apply Nat.le_floor
  have hS := sz_le_time hw hη hη4
  have h3 := logb_inv_gt_two hη hη4
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  set X := 1 + Real.logb 2 (1 / η) with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hℓ : (1 : ℝ) ≤ 1 + ℓ := by have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ; linarith
  set Y := (w : ℝ) * X * (1 + ℓ) with hY
  have hY1 : 1 ≤ Y := by
    rw [hY]
    have := mul_le_mul hw' hX1 (by norm_num) (by positivity)
    have := mul_le_mul this hℓ (by norm_num) (by positivity)
    simpa using this
  have hx' : (x : ℝ) ≤ K * ((w : ℝ) * (sz w ⌈1 / η⌉₊ : ℝ) * (1 + ℓ)) ^ e := by exact_mod_cast hx
  have hbase : (w : ℝ) * (sz w ⌈1 / η⌉₊ : ℝ) * (1 + ℓ) ≤ 5 * Y ^ 2 := by
    have hS0 : (0 : ℝ) ≤ sz w ⌈1 / η⌉₊ := by positivity
    calc (w : ℝ) * (sz w ⌈1 / η⌉₊ : ℝ) * (1 + ℓ) ≤ (w : ℝ) * (5 * (w * X)) * (1 + ℓ) := by
          gcongr
      _ = 5 * (w * w * X * (1 + ℓ)) := by ring
      _ ≤ 5 * Y ^ 2 := by
          rw [hY]
          have hXℓ : 1 ≤ X * (1 + ℓ) := by nlinarith
          have : (w : ℝ) * w * X * (1 + ℓ) ≤ (w * w * X * (1 + ℓ)) * (X * (1 + ℓ)) := by
            have h0 : 0 ≤ (w : ℝ) * w * X * (1 + ℓ) := by positivity
            nlinarith
          nlinarith
  calc (x : ℝ) ≤ K * ((w : ℝ) * (sz w ⌈1 / η⌉₊ : ℝ) * (1 + ℓ)) ^ e := hx'
    _ ≤ K * (5 * Y ^ 2) ^ e := by gcongr
    _ = ((K * 5 ^ e : ℕ) : ℝ) * Y ^ (2 * e) := by push_cast; rw [mul_pow, ← pow_mul]; ring
theorem spaceBudget_mono {w : ℕ} (hw : 1 ≤ w) {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4)
    {C C' c c' : ℕ} (hC : C ≤ C') (hc : c ≤ c') : spaceBudget C c w η ≤ spaceBudget C' c' w η := by
  unfold spaceBudget
  apply Nat.floor_le_floor
  have hL := one_le_L hw hη hη4
  have h1 : (1 + Real.logb 2 ((w : ℝ) / η)) ^ c ≤ (1 + Real.logb 2 ((w : ℝ) / η)) ^ c' :=
    pow_le_pow_right₀ hL hc
  have hC' : (C : ℝ) ≤ C' := by exact_mod_cast hC
  have : (0 : ℝ) ≤ (1 + Real.logb 2 ((w : ℝ) / η)) ^ c := by positivity
  gcongr
theorem timeBudget_mono {w : ℕ} (hw : 1 ≤ w) {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) (ℓ : ℕ)
    {C C' c c' : ℕ} (hC : C ≤ C') (hc : c ≤ c') :
    timeBudget C c w η ℓ ≤ timeBudget C' c' w η ℓ := by
  unfold timeBudget
  apply Nat.floor_le_floor
  have h3 := logb_inv_gt_two hη hη4
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hℓ : (1 : ℝ) ≤ 1 + ℓ := by have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ; linarith
  have hY1 : 1 ≤ (w : ℝ) * (1 + Real.logb 2 (1 / η)) * (1 + ℓ) := by
    have := mul_le_mul hw' (show (1 : ℝ) ≤ 1 + Real.logb 2 (1 / η) by linarith) (by norm_num)
      (by positivity)
    have := mul_le_mul this hℓ (by norm_num) (by positivity)
    simpa using this
  have h1 := pow_le_pow_right₀ hY1 hc
  have hC' : (C : ℝ) ≤ C' := by exact_mod_cast hC
  exact mul_le_mul hC' h1 (by positivity) (by positivity)
end HypRecov.TOP

end


