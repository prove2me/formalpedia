-- Prove2me | solution 1 for BeyondKappaQLS.proposition_12
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T06:38:52.794199+00:00
-- url     : https://prove2.me/submissions/dddafe5b-dae0-4a12-8936-148b126e513f

import Mathlib
import Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet

set_option autoImplicit false
namespace Prove2MeFourier
open Finset
open scoped BigOperators

theorem geom_mul_sub {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (1 - z) * (∑ k ∈ range n, z ^ k) = 1 - z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (1 - z) * (∑ k ∈ range (n + 1), z ^ k)
          = (1 - z) * (∑ k ∈ range n, z ^ k) + (1 - z) * z ^ n := by
            rw [sum_range_succ, mul_add]
      _ = 1 - z ^ (n + 1) := by rw [ih, pow_succ]; ring

theorem weighted_geom_mul_sub {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (1 - z) * (∑ k ∈ range n, (k : R) * z ^ k) =
      (∑ k ∈ range n, z ^ k) - 1 - ((n : R) - 1) * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (1 - z) * (∑ k ∈ range (n + 1), (k : R) * z ^ k)
          = (1 - z) * (∑ k ∈ range n, (k : R) * z ^ k) +
              (1 - z) * ((n : R) * z ^ n) := by rw [sum_range_succ, mul_add]
      _ = (∑ k ∈ range (n + 1), z ^ k) - 1 - (((n + 1 : ℕ) : R) - 1) * z ^ (n + 1) := by
        rw [ih, sum_range_succ, Nat.cast_succ, pow_succ]
        ring

theorem antiperiodic_weighted_geom {R : Type*} [CommRing R]
    (z : R) (n : ℕ) (hz : z ^ n = -1) :
    (1 - z) ^ 2 * (∑ k ∈ range n, (2 * (k : R) - n) * z ^ k) = 4 * z := by
  let S := ∑ k ∈ range n, z ^ k
  let T := ∑ k ∈ range n, (k : R) * z ^ k
  have hS : (1 - z) * S = 2 := by
    dsimp [S]
    rw [geom_mul_sub, hz]
    ring
  have hT : (1 - z) * T = S + n - 2 := by
    dsimp [T, S]
    rw [weighted_geom_mul_sub, hz]
    ring
  have hsum : (∑ k ∈ range n, (2 * (k : R) - n) * z ^ k) = 2 * T - n * S := by
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, S, T]
  rw [hsum]
  calc
    (1 - z) ^ 2 * (2 * T - (n : R) * S)
        = 2 * ((1 - z) * ((1 - z) * T)) - (n : R) * ((1 - z) * ((1 - z) * S)) := by ring
    _ = 4 * z := by
      rw [hT, hS, mul_sub, mul_add, hS]
      ring

theorem geom_zero_of_pow_one {R : Type*} [CommRing R] [IsDomain R] (q : R) (n : ℕ)
    (hq : q ≠ 1) (hp : q ^ n = 1) : (∑ j ∈ range n, q ^ j) = 0 := by
  have h := geom_mul_sub q n
  rw [hp, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hq.symm)

theorem root_orthogonal {ζ : ℂ} {n a b : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (ha : a < n) (hb : b < n) :
    (∑ j ∈ range n, (ζ ^ ((a : ℤ) - (b : ℤ))) ^ j) = (if a = b then (n : ℂ) else 0) := by
  by_cases hab : a = b
  · subst b
    simp
  rw [if_neg hab]
  apply geom_zero_of_pow_one
  · intro h
    have hd := (hζ.zpow_eq_one_iff_dvd _).mp h
    have hlt : ((a : ℤ) - (b : ℤ)).natAbs < (n : ℤ).natAbs := by
      simp only [Int.natAbs_natCast]
      omega
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt
    apply hab
    omega
  · rw [← zpow_natCast, ← zpow_mul, zpow_mul', hζ.zpow_eq_one, one_zpow]

theorem root_nodes_orthogonal {ζ : ℂ} {n a b : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (ha : a < n) (hb : b < n) (ρ : ℂ) :
    (∑ j ∈ range n, (ρ * ζ ^ j) ^ ((a : ℤ) - (b : ℤ))) =
      (if a = b then (n : ℂ) else 0) := by
  calc
    _ = (ρ ^ ((a : ℤ) - (b : ℤ))) *
        (∑ j ∈ range n, (ζ ^ ((a : ℤ) - (b : ℤ))) ^ j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_zpow]
      congr 1
      calc
        (ζ ^ j) ^ ((a : ℤ) - (b : ℤ)) = ζ ^ ((j : ℤ) * ((a : ℤ) - (b : ℤ))) := by
          rw [zpow_mul, zpow_natCast]
        _ = (ζ ^ ((a : ℤ) - (b : ℤ))) ^ j := by rw [zpow_mul', zpow_natCast]
    _ = _ := by
      rw [root_orthogonal hζ ha hb]
      split <;> simp_all

theorem phase_orthogonal {ζ ρ : ℂ} {n a b : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (ha : a < n) (hb : b < n) (x : ℕ → ℂ)
    (hx : ∀ j ∈ range n, x j ^ 2 = ρ * ζ ^ j) (hnz : ∀ j ∈ range n, x j ≠ 0) :
    (∑ j ∈ range n, x j ^ ((n : ℤ) - 2 * (b : ℤ)) *
        x j ^ (2 * (a : ℤ) - (n : ℤ))) = (if a = b then (n : ℂ) else 0) := by
  convert root_nodes_orthogonal hζ ha hb ρ using 1
  apply sum_congr rfl
  intro j hj
  rw [← zpow_add₀ (hnz j hj)]
  have hexp : (n : ℤ) - 2 * (b : ℤ) + (2 * (a : ℤ) - (n : ℤ)) =
      2 * ((a : ℤ) - (b : ℤ)) := by ring
  rw [hexp, zpow_mul, zpow_ofNat, hx j hj]

noncomputable def phaseWeights (n : ℕ) (x c : ℕ → ℂ) (j : ℕ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ b ∈ range n, c b * x j ^ ((n : ℤ) - 2 * (b : ℤ))

theorem phase_interpolation {ζ ρ : ℂ} {n a : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (ha : a < n) (x c : ℕ → ℂ)
    (hx : ∀ j ∈ range n, x j ^ 2 = ρ * ζ ^ j) (hnz : ∀ j ∈ range n, x j ≠ 0) :
    (∑ j ∈ range n, phaseWeights n x c j * x j ^ (2 * (a : ℤ) - (n : ℤ))) = c a := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  calc
    _ = (n : ℂ)⁻¹ * ∑ b ∈ range n, c b *
          (∑ j ∈ range n, x j ^ ((n : ℤ) - 2 * (b : ℤ)) *
            x j ^ (2 * (a : ℤ) - (n : ℤ))) := by
      simp only [phaseWeights, mul_assoc, ← mul_sum]
      congr 1
      simp only [sum_mul]
      rw [sum_comm]
      simp only [mul_assoc, ← mul_sum]
    _ = (n : ℂ)⁻¹ * (c a * n) := by
      congr 1
      calc
        _ = ∑ b ∈ range n, c b * (if a = b then (n : ℂ) else 0) := by
          apply sum_congr rfl
          intro b hb
          rw [phase_orthogonal hζ ha (mem_range.mp hb) x hx hnz]
        _ = _ := by
          rw [sum_eq_single a]
          · simp
          · intro b _ hba
            simp [Ne.symm hba]
          · simp [ha]
    _ = c a := by field_simp

theorem phase_weight_value {d j : ℕ} (hd : 0 < d) (x : ℕ → ℂ) (s : ℂ)
    (hx : x j ≠ 0) (hs : s ≠ 0)
    (hxpow : x j ^ d = Complex.I * (-1 : ℂ) ^ j)
    (hxsub : x j - (x j)⁻¹ = 2 * Complex.I * s) :
    phaseWeights d x (fun b => Complex.I * (2 * (b : ℂ) - d)) j =
      (-1 : ℂ) ^ j / ((d : ℂ) * s ^ 2) := by
  let z : ℂ := x j ^ (-2 : ℤ)
  let T := ∑ b ∈ range d, (2 * (b : ℂ) - d) * z ^ b
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hsign : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hz : z ≠ 0 := zpow_ne_zero _ hx
  have hzinv : z = ((x j)⁻¹) ^ 2 := by
    change x j ^ (- (2 : ℤ)) = ((x j)⁻¹) ^ 2
    rw [zpow_neg, zpow_ofNat, inv_pow]
  have hzp : z ^ d = -1 := calc
    z ^ d = (x j ^ d) ^ (-2 : ℤ) := by
      dsimp [z]
      rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]
    _ = -1 := by
      rw [hxpow, show (-2 : ℤ) = -(2 : ℤ) by rfl, zpow_neg, zpow_ofNat, mul_pow,
        Complex.I_sq, hsign]
      norm_num
  have hsub : 1 - z = (x j)⁻¹ * (x j - (x j)⁻¹) := by
    rw [hzinv, mul_sub, inv_mul_cancel₀ hx, pow_two]
  have hiden : (1 - z) ^ 2 = -4 * z * s ^ 2 := calc
    _ = (2 * Complex.I) ^ 2 * (((x j)⁻¹) ^ 2) * s ^ 2 := by
      rw [hsub, hxsub]
      ring
    _ = _ := by rw [mul_pow, Complex.I_sq, ← hzinv]; ring
  have hTs : s ^ 2 * T = -1 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (-4 : ℂ) ≠ 0 by norm_num) hz)
    calc
      _ = (1 - z) ^ 2 * T := by rw [hiden]; ring
      _ = 4 * z := antiperiodic_weighted_geom z d hzp
      _ = _ := by ring
  have hT : T = -(s ^ 2)⁻¹ := by
    apply mul_left_cancel₀ (pow_ne_zero _ hs)
    rw [hTs, mul_neg, mul_inv_cancel₀ (pow_ne_zero _ hs)]
  have hpow (b : ℕ) : x j ^ ((d : ℤ) - 2 * (b : ℤ)) = x j ^ d * z ^ b := by
    rw [sub_eq_add_neg, zpow_add₀ hx, zpow_natCast,
      show -(2 * (b : ℤ)) = -2 * (b : ℤ) by ring, zpow_mul, zpow_natCast]
  calc
    _ = (d : ℂ)⁻¹ * (Complex.I * (x j ^ d) * T) := by
      simp only [phaseWeights, T, mul_sum, hpow]
      congr 1
      funext b
      ring
    _ = _ := by
      rw [hxpow, hT, show Complex.I * (Complex.I * (-1 : ℂ) ^ j) =
        -((-1 : ℂ) ^ j) by rw [← mul_assoc, ← pow_two, Complex.I_sq, neg_one_mul]]
      field_simp

noncomputable def point (d j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ))
noncomputable def e (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
noncomputable def sample (d j : ℕ) : ℂ := e (point d j)

theorem e_ne_zero (t : ℝ) : e t ≠ 0 := Complex.exp_ne_zero _
theorem sample_ne_zero (d j : ℕ) : sample d j ≠ 0 := e_ne_zero _
theorem e_sub_inv (t : ℝ) : e t - (e t)⁻¹ = 2 * Complex.I * (Real.sin t : ℂ) := by
  rw [e, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

theorem sample_square {d : ℕ} (hd : 0 < d) (j : ℕ) :
    sample d j ^ 2 = Complex.exp ((Real.pi : ℂ) * Complex.I / d) *
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / d)) ^ j := by
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold sample e
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [point, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one, Nat.cast_ofNat]
  field_simp
  ring

theorem sample_pow {d : ℕ} (hd : 0 < d) (j : ℕ) :
    sample d j ^ d = Complex.I * (-1 : ℂ) ^ j := by
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  calc
    _ = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I + (j : ℂ) * ((Real.pi : ℂ) * Complex.I)) := by
      unfold sample e
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [point, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
      field_simp
      ring
    _ = _ := by
      rw [Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_nat_mul, Complex.exp_pi_mul_I]


theorem point_mem {d j : ℕ} (hj : j < d) : point d j ∈ Set.Ioo 0 Real.pi := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hjd : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show j + 1 ≤ d by omega)
  refine ⟨by unfold point; positivity, ?_⟩
  unfold point
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

theorem point_sin_pos {d j : ℕ} (hj : j < d) :
    0 < Real.sin (point d j) := Real.sin_pos_of_pos_of_lt_pi (point_mem hj).1 (point_mem hj).2

noncomputable def normalWeights (d j : ℕ) : ℂ :=
  phaseWeights d (sample d) (fun b => Complex.I * (2 * (b : ℂ) - d)) j

theorem normalWeights_value {d j : ℕ} (hj : j < d) :
    normalWeights d j = (-1 : ℂ) ^ j / ((d : ℂ) * (Real.sin (point d j) : ℂ) ^ 2) := by
  have hd : 0 < d := by omega
  apply phase_weight_value hd _ _ (sample_ne_zero _ _) _ (sample_pow hd j) (e_sub_inv _)
  exact_mod_cast (ne_of_gt (point_sin_pos hj))

theorem normal_mode_of_lt {d a : ℕ} (ha : a < d) :
    (∑ j ∈ range d, normalWeights d j * sample d j ^ (2 * (a : ℤ) - (d : ℤ))) =
      Complex.I * (2 * (a : ℂ) - (d : ℂ)) := by
  have hd : d ≠ 0 := by omega
  exact phase_interpolation (Complex.isPrimitiveRoot_exp d hd) ha _ _
    (fun j _ => sample_square (Nat.pos_of_ne_zero hd) j) (fun j _ => sample_ne_zero d j)

theorem sample_endpoints {d : ℕ} (hd : 0 < d) (j : ℕ) :
    sample d j ^ (d : ℤ) = -(sample d j ^ (-(d : ℤ))) := by
  rw [zpow_neg, zpow_natCast]
  have hnz : sample d j ^ d ≠ 0 := pow_ne_zero _ (sample_ne_zero _ _)
  have hsign : ((-1 : ℂ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hsq : sample d j ^ d * sample d j ^ d = -1 := by
    rw [← pow_two, sample_pow hd, mul_pow, Complex.I_sq, hsign, mul_one]
  apply mul_left_cancel₀ hnz
  rw [hsq, mul_neg, mul_inv_cancel₀ hnz]

theorem normal_mode {d a : ℕ} (hd : 0 < d) (ha : a ≤ d) :
    (∑ j ∈ range d, normalWeights d j * sample d j ^ (2 * (a : ℤ) - (d : ℤ))) =
      Complex.I * (2 * (a : ℂ) - (d : ℂ)) := by
  rcases lt_or_eq_of_le ha with h | heq
  · exact normal_mode_of_lt h
  subst a
  have hsum := normal_mode_of_lt (a := 0) hd
  simp only [Nat.cast_zero, mul_zero, zero_sub] at hsum
  rw [show (2 * (d : ℤ) - (d : ℤ)) = d by ring]
  simp_rw [sample_endpoints hd, mul_neg, sum_neg_distrib]
  rw [hsum]
  ring

theorem normalWeights_sample_pow {d j : ℕ} (hj : j < d) :
    normalWeights d j * sample d j ^ d = Complex.I * (‖normalWeights d j‖ : ℂ) := by
  have hd : 0 < d := by omega
  let v : ℝ := ((d : ℝ) * (Real.sin (point d j)) ^ 2)⁻¹
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hsp := point_sin_pos hj
  have hp : 0 < v := by dsimp [v]; positivity
  have hv : normalWeights d j = (v : ℂ) * (-1 : ℂ) ^ j := by
    rw [normalWeights_value hj]
    simp only [v, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
      div_eq_mul_inv, mul_comm]
  have hnorm : ‖normalWeights d j‖ = v := by
    rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, norm_pow, norm_neg,
      norm_one, one_pow, mul_one]
  have hsign : ((-1 : ℂ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hnorm, hv, sample_pow hd]
  calc
    _ = Complex.I * (v : ℂ) * ((-1 : ℂ) ^ j) ^ 2 := by ring
    _ = _ := by rw [hsign, mul_one]

theorem normalWeights_norm_sum {d : ℕ} (hd : 0 < d) :
    (∑ j ∈ range d, ‖normalWeights d j‖) = (d : ℝ) := by
  have hm := normal_mode (a := d) hd (le_rfl)
  rw [show (2 * (d : ℤ) - (d : ℤ)) = d by ring] at hm
  simp only [zpow_natCast] at hm
  have hsum : (∑ j ∈ range d, normalWeights d j * sample d j ^ d) = Complex.I * (d : ℂ) := by
    rw [hm]
    ring
  have hc : Complex.I * (↑(∑ j ∈ range d, ‖normalWeights d j‖) : ℂ) = Complex.I * (d : ℂ) := by
    rw [← hsum, Complex.ofReal_sum, mul_sum]
    apply sum_congr rfl
    intro j hj
    exact (normalWeights_sample_pow (mem_range.mp hj)).symm
  have hr := mul_left_cancel₀ Complex.I_ne_zero hc
  exact_mod_cast hr


theorem sample_sin_monomial {d : ℕ} (j : ℕ) (k : ℤ) :
    ((sample d j ^ 2) ^ k) * (Real.sin (point d j) : ℂ) =
      (sample d j ^ (2 * k + 1) - sample d j ^ (2 * k - 1)) / (2 * Complex.I) := by
  let x := sample d j
  have hx := sample_ne_zero d j
  have h2k : (x ^ 2) ^ k = x ^ (2 * k) := by rw [zpow_mul, zpow_ofNat]
  have hi : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hsin : (Real.sin (point d j) : ℂ) = (x - x⁻¹) / (2 * Complex.I) := by
    have hh : x - x⁻¹ = 2 * Complex.I * (Real.sin (point d j) : ℂ) := e_sub_inv _
    rw [hh]
    field_simp
  change (x ^ 2) ^ k * _ = (x ^ (2 * k + 1) - x ^ (2 * k - 1)) / _
  rw [h2k, hsin, ← mul_div_assoc, mul_sub, zpow_add_one₀ hx, zpow_sub_one₀ hx]

theorem normal_laurent_monomial {m d : ℕ} (hdm : d = 2 * m + 1)
    {k : ℤ} (hk : k ∈ Icc (-(m : ℤ)) (m : ℤ)) :
    (∑ j ∈ range d, normalWeights d j *
      ((sample d j ^ 2) ^ k * (Real.sin (point d j) : ℂ))) = 1 := by
  have hd : 0 < d := by omega
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  let a := (k + (m : ℤ)).toNat
  have haa : (a : ℤ) = k + m := by
    dsimp [a]
    exact Int.toNat_of_nonneg (by omega)
  have ha : a + 1 ≤ d := by omega
  have hlo := normal_mode (a := a) hd (show a ≤ d by omega)
  have hhi := normal_mode (a := a + 1) hd ha
  have hdmz : (d : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hdm
  rw [show 2 * (a : ℤ) - (d : ℤ) = 2 * k - 1 by omega] at hlo
  rw [show 2 * ((a + 1 : ℕ) : ℤ) - (d : ℤ) = 2 * k + 1 by omega] at hhi
  simp_rw [sample_sin_monomial, ← mul_div_assoc, mul_sub, div_eq_mul_inv, ← sum_mul,
    sum_sub_distrib]
  rw [hhi, hlo]
  push_cast
  have hi : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp
  ring

end Prove2MeFourier


namespace BeyondKappaQLS
open Finset Prove2MeFourier
open scoped BigOperators

private theorem e_norm (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
private theorem e_square (t : ℝ) : e t ^ 2 = e (2 * t) := by
  unfold e
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem e_period_sub (t : ℝ) : e (t - 2 * Real.pi) = e t := by
  unfold e
  push_cast
  rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

private theorem gval_image_bdd (m : ℕ) (c : ℤ → ℂ) :
    BddAbove ((fun θ : ℝ => ‖laurentPoly m c (e θ)‖ * |Real.sin (θ / 2)|) ''
      Set.Icc (-Real.pi) Real.pi) := by
  refine ⟨∑ k ∈ Icc (-(m : ℤ)) m, ‖c k‖, ?_⟩
  rintro _ ⟨θ, _, rfl⟩
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)).trans ?_
  unfold laurentPoly
  refine (norm_sum_le _ _).trans ?_
  simp [norm_zpow, e_norm]

private theorem bound_at_point (m : ℕ) (c : ℤ → ℂ) {d j : ℕ} (hj : j < d) :
    ‖laurentPoly m c (sample d j ^ 2) * (Real.sin (point d j) : ℂ)‖ ≤
      gval (laurentPoly m c) := by
  let t := point d j
  have ht : t ∈ Set.Ioo 0 Real.pi := point_mem hj
  have hsup (θ : ℝ) (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
      ‖laurentPoly m c (e θ)‖ * |Real.sin (θ / 2)| ≤ gval (laurentPoly m c) := by
    exact le_csSup (gval_image_bdd m c) ⟨θ, hθ, rfl⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  change ‖laurentPoly m c (e t ^ 2)‖ * |Real.sin t| ≤ _
  rw [e_square]
  by_cases hθ : 2 * t ≤ Real.pi
  · have h := hsup (2 * t) ⟨by linarith [ht.1, Real.pi_pos], hθ⟩
    rw [show (2 * t) / 2 = t by ring] at h
    exact h
  · have h := hsup (2 * t - 2 * Real.pi) ⟨by linarith, by linarith [ht.2, Real.pi_pos]⟩
    rw [e_period_sub, show (2 * t - 2 * Real.pi) / 2 = t - Real.pi by ring,
      Real.sin_sub_pi, abs_neg] at h
    exact h

private theorem laurent_weight_identity {m d : ℕ} {c : ℤ → ℂ} (hdm : d = 2 * m + 1)
    (h1 : laurentPoly m c 1 = 1) :
    (∑ j ∈ range d, normalWeights d j *
      (laurentPoly m c (sample d j ^ 2) * (Real.sin (point d j) : ℂ))) = 1 := by
  calc
    _ = ∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), c k *
          (∑ j ∈ range d, normalWeights d j *
            ((sample d j ^ 2) ^ k * (Real.sin (point d j) : ℂ))) := by
      simp only [laurentPoly, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), c k := by
      apply sum_congr rfl
      intro k hk
      rw [normal_laurent_monomial hdm hk, mul_one]
    _ = 1 := by simpa [laurentPoly] using h1

theorem proposition_12 (m : ℕ) (c : ℤ → ℂ) (h1 : laurentPoly m c 1 = 1) :
    1 / (2 * m + 1 : ℝ) ≤ gval (laurentPoly m c) := by
  let d : ℕ := 2 * m + 1
  have hd : 0 < d := by dsimp [d]; omega
  let v := fun j => laurentPoly m c (sample d j ^ 2) * (Real.sin (point d j) : ℂ)
  have hsum : ∑ j ∈ range d, normalWeights d j * v j = 1 := laurent_weight_identity rfl h1
  have hb : (1 : ℝ) ≤ (d : ℝ) * gval (laurentPoly m c) := calc
    1 = ‖∑ j ∈ range d, normalWeights d j * v j‖ := by rw [hsum, norm_one]
    _ ≤ ∑ j ∈ range d, ‖normalWeights d j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range d, ‖normalWeights d j‖ * gval (laurentPoly m c) := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bound_at_point m c (mem_range.mp hj)) (norm_nonneg _)
    _ = _ := by rw [← sum_mul, normalWeights_norm_sum hd]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m + 1)]
  simpa [d, mul_comm] using hb

end BeyondKappaQLS


theorem solution (m : ℕ) (c : ℤ → ℂ) (h1 : BeyondKappaQLS.laurentPoly m c 1 = 1) :
    1 / (2 * m + 1 : ℝ) ≤ BeyondKappaQLS.gval (BeyondKappaQLS.laurentPoly m c) :=
  BeyondKappaQLS.proposition_12 m c h1
