-- Prove2me | solution 1 for ElliottHalberstam.exists_norm_sum_vmLog_smooth_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:07.857836+00:00
-- url     : https://prove2.me/submissions/8386f8ec-7907-4c06-9722-aea0acb5a5ba

import Mathlib
import Definitions.hex_f8.hex_a4.Def_EH_SmoothedSums
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow
import Theorems.hex_e4.hex_44.Thm_ElliottHalberstam_exists_norm_LSeries_vonMangoldt_le_of_siegel
import Theorems.hex_92.hex_2a.Thm_ElliottHalberstam_norm_perronKernel_le
import Theorems.hex_f3.hex_11.Thm_ElliottHalberstam_norm_sum_smooth_le_of_LSeries_bound

section
open Finset LSeries Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- `(log)^j f` in closed form. -/
theorem logMul_iterate_apply (f : ℕ → ℂ) (j n : ℕ) :
    logMul^[j] f n = ((Real.log n : ℝ) : ℂ) ^ j * f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', logMul, ih, Complex.natCast_log, pow_succ]; ring

end ElliottHalberstam
end

section
open Finset MeasureTheory

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

theorem LSeriesSummable_vmLog (k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (vmLog k χ) s := by
  set f : ℕ → ℂ := (fun n : ℕ ↦ χ n) * (fun n : ℕ ↦ (Λ n : ℂ)) with hf
  have hfabs : LSeries.abscissaOfAbsConv f ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simpa using hy)
  have h : LSeriesSummable (LSeries.logMul^[k] f) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (by rw [LSeries.absicssaOfAbsConv_logPowMul]; exact lt_of_le_of_lt hfabs (by exact_mod_cast hs))
  refine (LSeriesSummable_congr s fun {n} _ ↦ ?_).1 h
  rw [logMul_iterate_apply, hf, Pi.mul_apply, vmLog, mul_comm]

/-- `|c + 2πiξ| ≤ 8 (1 + |ξ|)` for `0 ≤ c ≤ 2`. -/
theorem norm_add_mul_I_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 2) (ξ : ℝ) :
    ‖(c : ℂ) + 2 * Real.pi * ξ * Complex.I‖ ≤ 8 * (1 + |ξ|) := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Complex.norm_ofNat, abs_of_pos Real.pi_pos, mul_one]
  have hπ := Real.pi_lt_four
  have := abs_nonneg ξ
  nlinarith

end ElliottHalberstam
end

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam
set_option maxHeartbeats 1000000 in
theorem solution (hS : SiegelStatement) (k : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q), χ ≠ 1 → (q : ℝ) ≤ Real.log y ^ A →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmLog k χ n * ((1 - n / y : ℝ) : ℂ)‖
        ≤ C * y * (Real.log y ^ (7 / 8 : ℝ)) ^ (k + 1) := by
  set ε : ℝ := 1 / (16 * A) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hAε : A * ε = 1 / 16 := by rw [hε]; field_simp
  obtain ⟨M, hM, c₃, hc₃, hD⟩ := exists_norm_LSeries_vonMangoldt_le_of_siegel hS k hε0
  set η : ℝ := min (1 / 2) (1 / (16 * A)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hAη : A * η ≤ 1 / 16 := by
    calc A * η ≤ A * (1 / (16 * A)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le
      _ = 1 / 16 := by field_simp
  obtain ⟨K₁, hK₁, hpoly⟩ := exists_polylog_le_rpow (B := ((3 * (k + 1) : ℕ) : ℝ)) (δ := η)
    (by exact_mod_cast (by omega : 0 < 3 * (k + 1))) hη0
  have hI : Integrable fun ξ : ℝ ↦ (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) :=
    integrable_one_add_norm (E := ℝ) (r := 3 / 2) (by simp; norm_num)
  set I₀ : ℝ := ∫ ξ : ℝ, (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) with hI₀
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun ξ ↦ by positivity
  set M₁ : ℝ := M * K₁ * (k + 9) with hM₁
  have hM₁0 : 0 < M₁ := by rw [hM₁]; positivity
  set L₀ : ℝ := max 1 ((1 / c₃) ^ 2) with hL₀
  refine ⟨4 * Real.exp 1 * M₁ * I₀ + 1, by positivity, Real.exp L₀, fun y hy q _ χ hχ hq ↦ ?_⟩
  have hy0 : 0 < y := (Real.exp_pos _).trans_le hy
  set L : ℝ := Real.log y with hL
  have hLL₀ : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hy
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLL₀
  have hL0 : 0 < L := by linarith
  have hLc : 1 / c₃ ≤ √L := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hLL₀)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hL16 : 1 ≤ L ^ (1 / 16 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hqε : (q : ℝ) ^ ε ≤ L ^ (1 / 16 : ℝ) := by
    calc (q : ℝ) ^ ε ≤ (L ^ A) ^ ε := Real.rpow_le_rpow hq0.le hq hε0.le
      _ = L ^ (1 / 16 : ℝ) := by rw [← Real.rpow_mul hL0.le, hAε]
  have hqη : (q : ℝ) ^ η ≤ L ^ (1 / 16 : ℝ) := by
    calc (q : ℝ) ^ η ≤ (L ^ A) ^ η := Real.rpow_le_rpow hq0.le hq hη0.le
      _ = L ^ (A * η) := by rw [← Real.rpow_mul hL0.le]
      _ ≤ L ^ (1 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hAη
  set c : ℝ := 1 + 1 / L with hc
  have hc1 : 1 < c := by rw [hc]; have : 0 < 1 / L := by positivity
                         linarith
  have hc2 : c ≤ 2 := by
    rw [hc]; have : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
    linarith
  -- the condition `σ − 1 ≤ c₃ q^{-ε}`
  have hcond : c - 1 ≤ c₃ * (q : ℝ) ^ (-ε) := by
    have h1 : L ^ (1 / 16 : ℝ) ≤ √L := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : √L ≤ c₃ * L := by
      have hsq : √L * √L = L := Real.mul_self_sqrt hL0.le
      have hs0 : 0 ≤ √L := Real.sqrt_nonneg L
      have : √L * (1 / c₃) ≤ √L * √L := mul_le_mul_of_nonneg_left hLc hs0
      rw [hsq, mul_one_div, div_le_iff₀ hc₃] at this
      linarith
    have h3 : (q : ℝ) ^ ε ≤ c₃ * L := hqε.trans (h1.trans h2)
    have hqεpos : 0 < (q : ℝ) ^ ε := Real.rpow_pos_of_pos hq0 _
    rw [hc, add_sub_cancel_left, Real.rpow_neg hq0.le, ← div_eq_mul_inv, div_le_div_iff₀ hL0 hqεpos]
    linarith
  set Lam : ℝ := (L ^ (7 / 8 : ℝ)) ^ (k + 1) with hLam
  have hLam0 : 0 < Lam := by rw [hLam]; positivity
  set s : ℝ → ℂ := fun ξ ↦ (c : ℂ) + 2 * Real.pi * ξ * Complex.I with hs
  have hsre : ∀ ξ, (s ξ).re = c := fun ξ ↦ by simp [hs]
  -- pointwise bound for the Dirichlet series
  have hpt : ∀ ξ : ℝ, ‖LSeries (vmLog k χ) (s ξ)‖ ≤ M₁ * Lam * (1 + |ξ|) ^ (1 / 2 : ℝ) := by
    intro ξ
    have hξ0 : 0 ≤ |ξ| := abs_nonneg ξ
    have hsn : ‖s ξ‖ ≤ 8 * (1 + |ξ|) := norm_add_mul_I_le (by linarith) hc2 ξ
    have hsn1 : 1 ≤ ‖s ξ‖ := by
      have := (le_abs_self _).trans (Complex.abs_re_le_norm (s ξ)); rw [hsre] at this; linarith
    have h := hD q χ hχ (s ξ) (by rw [hsre]; exact hc1) (by rw [hsre]; exact hc2)
      (by rw [hsre]; exact hcond)
    rw [hsre] at h
    have hcL : (c - 1) ^ (-(3 / 4 : ℝ)) = L ^ (3 / 4 : ℝ) := by
      rw [hc, add_sub_cancel_left, one_div, Real.inv_rpow hL0.le, ← Real.rpow_neg hL0.le, neg_neg]
    rw [hcL] at h
    set T' : ℝ := 1 + Real.log (q * ((k + 1 : ℕ) + ‖s ξ‖)) with hT'
    set Z : ℝ := q * ((k + 9) * (1 + |ξ|)) with hZ
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hinner : ((k + 1 : ℕ) : ℝ) + ‖s ξ‖ ≤ (k + 9) * (1 + |ξ|) := by
      have e : ((k : ℝ) + 9) * (1 + |ξ|) = k + 9 + k * |ξ| + 9 * |ξ| := by ring
      have := mul_nonneg hk0 hξ0
      push_cast; linarith
    have hinner1 : 1 ≤ ((k + 1 : ℕ) : ℝ) + ‖s ξ‖ := by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hZle : q * (((k + 1 : ℕ) : ℝ) + ‖s ξ‖) ≤ Z :=
      mul_le_mul_of_nonneg_left hinner hq0.le
    have hZ1' : 1 ≤ q * (((k + 1 : ℕ) : ℝ) + ‖s ξ‖) := one_le_mul_of_one_le_of_one_le hq1 hinner1
    have hZ1 : 1 ≤ Z := hZ1'.trans hZle
    have hT'0 : 1 ≤ T' := by have := Real.log_nonneg hZ1'; rw [hT']; linarith
    have hT'le : T' ≤ 2 + Real.log Z := by
      have := Real.log_le_log (by linarith) hZle
      rw [hT']; linarith
    have hT'pow : (T' ^ 3) ^ (k + 1) ≤ K₁ * Z ^ η := by
      have h1 := hpoly Z hZ1
      rw [Real.rpow_natCast] at h1
      calc (T' ^ 3) ^ (k + 1) = T' ^ (3 * (k + 1)) := (pow_mul _ _ _).symm
        _ ≤ (2 + Real.log Z) ^ (3 * (k + 1)) := pow_le_pow_left₀ (by linarith) hT'le _
        _ ≤ K₁ * Z ^ η := h1
    have hk9 : (1 : ℝ) ≤ (k + 9) * (1 + |ξ|) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hZη : Z ^ η ≤ L ^ (1 / 16 : ℝ) * ((k + 9) * (1 + |ξ|) ^ (1 / 2 : ℝ)) := by
      rw [hZ, Real.mul_rpow hq0.le (by linarith)]
      refine mul_le_mul hqη ?_ (Real.rpow_nonneg (by linarith) _) (by linarith)
      calc ((k + 9) * (1 + |ξ|)) ^ η ≤ ((k + 9) * (1 + |ξ|)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk9 hη2
        _ = ((k : ℝ) + 9) ^ (1 / 2 : ℝ) * (1 + |ξ|) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by linarith) (by linarith)
        _ ≤ (k + 9) * (1 + |ξ|) ^ (1 / 2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
            calc ((k : ℝ) + 9) ^ (1 / 2 : ℝ) ≤ ((k : ℝ) + 9) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = k + 9 := Real.rpow_one _
    have hLq : (L ^ (3 / 4 : ℝ) * (q : ℝ) ^ ε) ^ (k + 1) ≤ (L ^ (13 / 16 : ℝ)) ^ (k + 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc L ^ (3 / 4 : ℝ) * (q : ℝ) ^ ε ≤ L ^ (3 / 4 : ℝ) * L ^ (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_left hqε (Real.rpow_nonneg hL0.le _)
        _ = L ^ (13 / 16 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
    have hLamsplit : (L ^ (13 / 16 : ℝ)) ^ (k + 1) * (L ^ (1 / 16 : ℝ)) ^ (k + 1) = Lam := by
      rw [hLam, ← mul_pow, ← Real.rpow_add hL0]; norm_num
    have hL16pow : L ^ (1 / 16 : ℝ) ≤ (L ^ (1 / 16 : ℝ)) ^ (k + 1) :=
      le_self_pow₀ hL16 (by omega)
    have hrp0 : 0 ≤ (1 + |ξ|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ‖LSeries (vmLog k χ) (s ξ)‖
        ≤ M * (T' ^ 3 * L ^ (3 / 4 : ℝ) * (q : ℝ) ^ ε) ^ (k + 1) := h
      _ = M * ((T' ^ 3) ^ (k + 1) * (L ^ (3 / 4 : ℝ) * (q : ℝ) ^ ε) ^ (k + 1)) := by
          rw [mul_assoc (T' ^ 3), mul_pow]
      _ ≤ M * ((K₁ * (L ^ (1 / 16 : ℝ) * ((k + 9) * (1 + |ξ|) ^ (1 / 2 : ℝ))))
            * (L ^ (13 / 16 : ℝ)) ^ (k + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM.le
          refine mul_le_mul (hT'pow.trans (mul_le_mul_of_nonneg_left hZη hK₁.le)) hLq
            (by positivity) (by positivity)
      _ ≤ M * ((K₁ * ((L ^ (1 / 16 : ℝ)) ^ (k + 1) * ((k + 9) * (1 + |ξ|) ^ (1 / 2 : ℝ))))
            * (L ^ (13 / 16 : ℝ)) ^ (k + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM.le
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ hK₁.le
          exact mul_le_mul_of_nonneg_right hL16pow (by positivity)
      _ = M₁ * Lam * (1 + |ξ|) ^ (1 / 2 : ℝ) := by rw [← hLamsplit, hM₁]; ring
  -- apply the Perron bound
  set G : ℝ → ℝ := fun ξ ↦ 4 * M₁ * Lam * (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) with hG
  have hGint : Integrable G := hI.const_mul _
  have hbound : ∀ ξ : ℝ, ‖LSeries (vmLog k χ) ((c : ℂ) + 2 * Real.pi * ξ * Complex.I)‖
      * ‖perronKernel c ξ‖ ≤ G ξ := by
    intro ξ
    have h1 := hpt ξ
    have h2 := norm_perronKernel_le hc1.le ξ
    rw [Real.norm_eq_abs] at h2
    have hξ1 : 0 < 1 + |ξ| := by have := abs_nonneg ξ; linarith
    have hadd : (1 + |ξ|) ^ (1 / 2 : ℝ) * (1 + |ξ|) ^ (-(2 : ℝ)) = (1 + |ξ|) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hξ1]; norm_num
    calc _ ≤ (M₁ * Lam * (1 + |ξ|) ^ (1 / 2 : ℝ)) * (4 * (1 + |ξ|) ^ (-(2 : ℝ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 4 * M₁ * Lam * ((1 + |ξ|) ^ (1 / 2 : ℝ) * (1 + |ξ|) ^ (-(2 : ℝ))) := by ring
      _ = G ξ := by rw [hadd, hG]; simp only [Real.norm_eq_abs]
  have hperron := norm_sum_smooth_le_of_LSeries_bound hc1.le hy0
    (LSeriesSummable_vmLog k χ (by simpa using hc1)) hGint hbound
  have hintG : ∫ ξ, G ξ = 4 * M₁ * Lam * I₀ := by rw [hG, integral_const_mul]
  have hyc : y ^ c = y * Real.exp 1 := by
    rw [hc, Real.rpow_add hy0, Real.rpow_one, Real.rpow_def_of_pos hy0, ← hL,
      mul_one_div_cancel hL0.ne']
  rw [hintG, hyc] at hperron
  refine hperron.trans ?_
  have : 0 ≤ y * Lam := by positivity
  calc y * Real.exp 1 * (4 * M₁ * Lam * I₀) = (4 * Real.exp 1 * M₁ * I₀) * (y * Lam) := by ring
    _ ≤ (4 * Real.exp 1 * M₁ * I₀ + 1) * (y * Lam) :=
        mul_le_mul_of_nonneg_right (by linarith) this
    _ = (4 * Real.exp 1 * M₁ * I₀ + 1) * y * Lam := by ring
