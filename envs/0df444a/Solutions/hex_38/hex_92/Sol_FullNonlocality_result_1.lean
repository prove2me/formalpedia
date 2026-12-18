-- Prove2me | solution 1 for FullNonlocality.result_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:26:32.710696+00:00
-- url     : https://prove2.me/submissions/61583572-d017-48e0-98c9-ab2f230c597e

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_65.hex_a5.Def_FullNonlocality_IsMUBFamily
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt
import Theorems.hex_97.hex_37.Thm_FullNonlocality_theorem_3
import Theorems.hex_8a.hex_97.Thm_FullNonlocality_result_appF_qutrit

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open FullNonlocality Matrix
open scoped ComplexOrder

namespace Chirp

/-- `ζ = e^{iπ/d}`, a primitive `2d`-th root of unity. -/
noncomputable def zeta (d : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / d)

lemma zeta_ne_zero (d : ℕ) : zeta d ≠ 0 := Complex.exp_ne_zero _

lemma zeta_pow_two_d (d : ℕ) (hd : d ≠ 0) : zeta d ^ (2 * d) = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have : ((2 * d : ℕ) : ℂ) * (Real.pi * Complex.I / d) = 2 * Real.pi * Complex.I := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    push_cast; field_simp
  rw [this, Complex.exp_two_pi_mul_I]

lemma zeta_zpow_two_d (d : ℕ) (hd : d ≠ 0) (k : ℤ) : zeta d ^ (2 * (d : ℤ) * k) = 1 := by
  rw [_root_.zpow_mul, show (2 * (d : ℤ)) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    zeta_pow_two_d d hd, _root_.one_zpow]

lemma zeta_periodic (d : ℕ) (hd : d ≠ 0) (n k : ℤ) :
    zeta d ^ (n + 2 * (d : ℤ) * k) = zeta d ^ n := by
  rw [zpow_add₀ (zeta_ne_zero d), zeta_zpow_two_d d hd, mul_one]

lemma norm_zeta (d : ℕ) : ‖zeta d‖ = 1 := by
  unfold zeta
  rw [Complex.norm_exp]
  simp

lemma star_zeta (d : ℕ) : star (zeta d) = (zeta d)⁻¹ := by
  unfold zeta
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofReal, map_div₀]
  ring

lemma star_zeta_zpow (d : ℕ) (n : ℤ) : star (zeta d ^ n) = zeta d ^ (-n) := by
  rw [star_zpow₀, star_zeta, _root_.inv_zpow']


lemma zeta_zpow_eq_exp (d : ℕ) (n : ℤ) :
    zeta d ^ n = Complex.exp (n * (Real.pi * Complex.I / d)) := by
  unfold zeta; rw [Complex.exp_int_mul]

lemma zeta_two_mul_eq_one_iff (d : ℕ) (hd : 0 < d) (a : ℤ) :
    zeta d ^ (2 * a) = 1 ↔ (d : ℤ) ∣ a := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [zeta_zpow_eq_exp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h4 : (2 * (a : ℂ)) * (Real.pi * Complex.I) = (n * (2 * Real.pi * Complex.I)) * d := by
      have := hn
      push_cast at this
      rw [mul_div_assoc', div_eq_iff hd'] at this
      exact this
    have h2 : (2 * Real.pi * Complex.I : ℂ) * ((a : ℂ) - n * d) = 0 := by
      linear_combination h4
    have h3 : (a : ℂ) = n * d := by
      rcases mul_eq_zero.mp h2 with h | h
      · exfalso; simp [hpi, hI] at h
      · linear_combination h
    refine ⟨n, ?_⟩
    have : ((a : ℤ) : ℂ) = ((d * n : ℤ) : ℂ) := by push_cast; rw [h3]; ring
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp

lemma geom (d : ℕ) (hd : 0 < d) (a : ℤ) :
    ∑ j : Fin d, zeta d ^ (2 * a * (j : ℤ)) = if (d : ℤ) ∣ a then (d : ℂ) else 0 := by
  have e : ∀ j : Fin d, zeta d ^ (2 * a * (j : ℤ)) = (zeta d ^ (2 * a)) ^ (j : ℕ) := by
    intro j; rw [_root_.zpow_mul, zpow_natCast]
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => (zeta d ^ (2 * a)) ^ j)]
  split_ifs with h
  · rw [(zeta_two_mul_eq_one_iff d hd a).mpr h]
    simp
  · have hne : zeta d ^ (2 * a) ≠ 1 := fun h' => h ((zeta_two_mul_eq_one_iff d hd a).mp h')
    rw [geom_sum_eq hne]
    have hpow : (zeta d ^ (2 * a)) ^ d = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, show 2 * a * (d : ℤ) = 2 * (d : ℤ) * a by ring,
        zeta_zpow_two_d d hd.ne' a]
    rw [hpow, sub_self, zero_div]


/-- The chirp phase `φ_m(x) = x(x+d) + 2mx`. -/
def phi (d : ℕ) (m : ℤ) (x : ℤ) : ℤ := x * (x + d) + 2 * m * x

lemma phi_periodic (d : ℕ) (hd : d ≠ 0) (m x t : ℤ) :
    zeta d ^ phi d m (x + d * t) = zeta d ^ phi d m x := by
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self t
  have : phi d m (x + d * t) = phi d m x + 2 * (d : ℤ) * (x * t + m * t + d * r) := by
    unfold phi
    have : (d : ℤ) * (d : ℤ) * (t * (t + 1)) = 2 * d * (d * r) := by rw [hr]; ring
    linear_combination this
  rw [this, zeta_periodic d hd]

lemma fin_add_val (d : ℕ) (j a : Fin d) :
    (((j + a : Fin d) : ℕ) : ℤ) = (j : ℤ) + (a : ℤ) + d * (-(((j : ℕ) + (a : ℕ)) / d : ℕ)) := by
  rw [Fin.val_add]
  have h := Nat.mod_add_div ((j : ℕ) + (a : ℕ)) d
  have h2 : ((((j : ℕ) + (a : ℕ)) % d : ℕ) : ℤ) =
      ((j : ℕ) + (a : ℕ) : ℤ) - d * ((((j : ℕ) + (a : ℕ)) / d : ℕ) : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    simp only [Nat.cast_add, Nat.cast_mul] at this
    linarith
  rw [h2]
  push_cast
  ring

lemma chirp_sq (d : ℕ) (hd : 0 < d) (m : ℤ) :
    (∑ j : Fin d, zeta d ^ phi d m j) * star (∑ j : Fin d, zeta d ^ phi d m j) = d := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [star_sum, Finset.sum_mul_sum]
  simp only [star_zeta_zpow]
  rw [Finset.sum_comm]
  have hshift : ∀ j' : Fin d, ∑ j : Fin d, zeta d ^ phi d m j * zeta d ^ (-phi d m j') =
      ∑ a : Fin d, zeta d ^ ((a : ℤ) * a + a * d + 2 * m * a) * zeta d ^ (2 * (a : ℤ) * j') := by
    intro j'
    rw [← Fintype.sum_equiv (Equiv.addLeft j')
      (fun a => zeta d ^ phi d m (((j' + a : Fin d) : ℕ) : ℤ) * zeta d ^ (-phi d m j')) _
      (fun a => rfl)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [fin_add_val, phi_periodic d hd.ne', ← zpow_add₀ (zeta_ne_zero d),
      ← zpow_add₀ (zeta_ne_zero d)]
    congr 1
    unfold phi
    ring
  simp only [hshift]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, geom d hd]
  rw [Finset.sum_eq_single (0 : Fin d)]
  · simp
  · intro a _ ha
    rw [if_neg, mul_zero]
    intro hdiv
    apply ha
    have h1 : (a : ℕ) < d := a.isLt
    have h2 : (d : ℤ) ∣ (a : ℤ) := hdiv
    have h3 : (a : ℕ) = 0 := by
      have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity) (by exact_mod_cast h1) h2
      exact_mod_cast this
    exact Fin.ext h3
  · simp

end Chirp

namespace MaxEnt3

open Chirp

/-- Three orthonormal bases of `ℂ^d`: standard (`x = 0`), Fourier (`x = 1`) and chirp (`x = 2`). -/
noncomputable def bv (d : ℕ) (x : Fin 3) (k : Fin d) (j : Fin d) : ℂ :=
  if x = 0 then (if j = k then 1 else 0)
  else if x = 1 then ((Real.sqrt d)⁻¹ : ℝ) * zeta d ^ (2 * (k : ℤ) * (j : ℤ))
  else ((Real.sqrt d)⁻¹ : ℝ) * zeta d ^ phi d k j

lemma inv_sqrt_sq (d : ℕ) (hd : 0 < d) :
    (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = 1 / (d : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  push_cast; ring

lemma star_inv_sqrt (d : ℕ) : star ((((Real.sqrt d)⁻¹ : ℝ)) : ℂ) = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) :=
  Complex.conj_ofReal _

lemma dvd_sub_iff_eq (d : ℕ) (j j' : Fin d) : (d : ℤ) ∣ ((j : ℤ) - (j' : ℤ)) ↔ j = j' := by
  constructor
  · intro h
    have h1 := j.isLt
    have h2 := j'.isLt
    obtain ⟨c, hc⟩ := h
    have : c = 0 := by
      by_contra hc0
      rcases lt_or_gt_of_ne hc0 with h3 | h3
      · have : (d : ℤ) * c ≤ -d := by nlinarith
        omega
      · have : (d : ℤ) * c ≥ d := by nlinarith
        omega
    subst this
    exact Fin.ext (by omega)
  · rintro rfl; simp

lemma bv_complete (d : ℕ) (hd : 0 < d) (x : Fin 3) (j j' : Fin d) :
    ∑ k, bv d x k j * star (bv d x k j') = if j = j' then 1 else 0 := by
  have h := inv_sqrt_sq d hd
  have hs := star_inv_sqrt d
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hx0 : x = 0
  · subst hx0
    simp only [bv, if_true]
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [if_neg (Ne.symm hk), zero_mul]) (by simp)]
    rw [if_pos rfl, one_mul]
    by_cases hj : j = j'
    · subst hj; simp
    · rw [if_neg (Ne.symm hj), if_neg hj, star_zero]
  · by_cases hx1 : x = 1
    · subst hx1
      simp only [bv, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, star_mul', hs,
        star_zeta_zpow]
      have e : ∀ k : Fin d, (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (2 * (k : ℤ) * (j : ℤ)) *
          ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (-(2 * (k : ℤ) * (j' : ℤ)))) =
          1 / (d : ℂ) * zeta d ^ (2 * ((j : ℤ) - (j' : ℤ)) * (k : ℤ)) := by
        intro k
        rw [← h, mul_mul_mul_comm, ← zpow_add₀ (zeta_ne_zero d)]
        congr 2; ring
      simp only [e, ← Finset.mul_sum, geom d hd, dvd_sub_iff_eq]
      split_ifs <;> first | (field_simp; done) | simp
    · have hx2 : x = 2 := by fin_cases x <;> simp_all
      subst hx2
      simp only [bv, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false,
        star_mul', hs, star_zeta_zpow]
      have e : ∀ k : Fin d, (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ phi d k j *
          ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (-phi d k j')) =
          1 / (d : ℂ) * zeta d ^ ((j : ℤ) * (j + d) - (j' : ℤ) * (j' + d)) *
            zeta d ^ (2 * ((j : ℤ) - (j' : ℤ)) * (k : ℤ)) := by
        intro k
        rw [mul_mul_mul_comm, ← zpow_add₀ (zeta_ne_zero d), h, mul_assoc,
          ← zpow_add₀ (zeta_ne_zero d)]
        congr 2; unfold phi; ring
      simp only [e, ← Finset.mul_sum, geom d hd, dvd_sub_iff_eq]
      split_ifs with hj
      · subst hj; simp; field_simp
      · simp

lemma bv_norm (d : ℕ) (hd : 0 < d) (x : Fin 3) (k : Fin d) :
    ∑ j, bv d x k j * star (bv d x k j) = 1 := by
  have h := inv_sqrt_sq d hd
  have hs := star_inv_sqrt d
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hz : ∀ n : ℤ, zeta d ^ n * zeta d ^ (-n) = 1 := fun n => by
    rw [← zpow_add₀ (zeta_ne_zero d), add_neg_cancel, zpow_zero]
  by_cases hx0 : x = 0
  · subst hx0
    simp [bv, Finset.sum_ite_eq']
  · by_cases hx1 : x = 1
    · subst hx1
      simp only [bv, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, star_mul', hs,
        star_zeta_zpow]
      have e : ∀ j : Fin d, (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (2 * (k : ℤ) * (j : ℤ)) *
          ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (-(2 * (k : ℤ) * (j : ℤ)))) = 1 / (d : ℂ) := by
        intro j; rw [mul_mul_mul_comm, h, hz, mul_one]
      simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · have hx2 : x = 2 := by fin_cases x <;> simp_all
      subst hx2
      simp only [bv, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false,
        star_mul', hs, star_zeta_zpow]
      have e : ∀ j : Fin d, (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ phi d k j *
          ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * zeta d ^ (-phi d k j)) = 1 / (d : ℂ) := by
        intro j; rw [mul_mul_mul_comm, h, hz, mul_one]
      simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp


lemma norm_zeta_zpow (d : ℕ) (n : ℤ) : ‖zeta d ^ n‖ = 1 := by
  rw [norm_zpow, norm_zeta, _root_.one_zpow]

lemma norm_sq_bv (d : ℕ) (hd : 0 < d) (x : Fin 3) (hx : x ≠ 0) (k j : Fin d) :
    ‖bv d x k j‖ ^ 2 = 1 / (d : ℝ) := by
  have hs : ‖(((Real.sqrt d)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / (d : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  unfold bv
  rw [if_neg hx]
  split_ifs <;> rw [norm_mul, mul_pow, hs, norm_zeta_zpow, one_pow, mul_one]


lemma bv_cross_01e (d : ℕ) (hd : 0 < d) (x' : Fin 3) (hx' : x' ≠ 0) (k k' : Fin d) :
    ‖∑ a, bv d 0 k a * star (bv d x' k' a)‖ ^ 2 = 1 / (d : ℝ) := by
  have e : ∑ a, bv d 0 k a * star (bv d x' k' a) = star (bv d x' k' k) := by
    simp only [bv, if_true]
    rw [Finset.sum_eq_single k (fun a _ ha => by rw [if_neg ha, zero_mul]) (by simp), if_pos rfl,
      one_mul]
  rw [e, norm_star, norm_sq_bv d hd x' hx']

lemma bv_cross_10e (d : ℕ) (hd : 0 < d) (x : Fin 3) (hx : x ≠ 0) (k k' : Fin d) :
    ‖∑ a, bv d x k a * star (bv d 0 k' a)‖ ^ 2 = 1 / (d : ℝ) := by
  have e : ∑ a, bv d x k a * star (bv d 0 k' a) = bv d x k k' := by
    simp only [bv, if_true]
    rw [Finset.sum_eq_single k' (fun a _ ha => by rw [if_neg ha, star_zero, mul_zero]) (by simp),
      if_pos rfl, star_one, mul_one]
  rw [e, norm_sq_bv d hd x hx]

lemma bv_cross_12e (d : ℕ) (hd0 : 0 < d) (k k' : Fin d) :
    ‖∑ a, bv d 1 k a * star (bv d 2 k' a)‖ ^ 2 = 1 / (d : ℝ) := by
  have h := inv_sqrt_sq d hd0
  have hs := star_inv_sqrt d
  have e : ∑ a, bv d 1 k a * star (bv d 2 k' a) =
      1 / (d : ℂ) * star (∑ a : Fin d, zeta d ^ phi d ((k' : ℤ) - k) a) := by
    simp only [bv, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, if_false, if_true, star_mul', hs, star_zeta_zpow, star_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_mul_mul_comm, h, ← zpow_add₀ (zeta_ne_zero d)]
    congr 2
    unfold phi; ring
  rw [e, norm_mul, mul_pow, norm_star]
  have hS : ‖∑ a : Fin d, zeta d ^ phi d ((k' : ℤ) - k) a‖ ^ 2 = d := by
    have := chirp_sq d hd0 ((k' : ℤ) - k)
    have h1 : (Complex.normSq (∑ a : Fin d, zeta d ^ phi d ((k' : ℤ) - k) a) : ℂ) = d := by
      rw [← Complex.mul_conj]; exact this
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast h1
  rw [hS]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  rw [norm_div, norm_one, Complex.norm_natCast]
  field_simp

lemma bv_cross_e (d : ℕ) (hd : 0 < d) (x x' : Fin 3) (hx : x ≠ x') (k k' : Fin d) :
    ‖∑ a, bv d x k a * star (bv d x' k' a)‖ ^ 2 = 1 / (d : ℝ) := by
  fin_cases x <;> fin_cases x' <;> simp at hx
  · exact bv_cross_01e d hd 1 (by decide) k k'
  · exact bv_cross_01e d hd 2 (by decide) k k'
  · exact bv_cross_10e d hd 1 (by decide) k k'
  · exact bv_cross_12e d hd k k'
  · exact bv_cross_10e d hd 2 (by decide) k k'
  · have e : ∑ a, bv d 2 k a * star (bv d 1 k' a) =
        star (∑ a, bv d 1 k' a * star (bv d 2 k a)) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [star_mul', star_star, mul_comm]
    rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl]
    rw [e, norm_star]
    exact bv_cross_12e d hd k' k

/-- Three mutually unbiased bases in every dimension. -/
theorem mub3 (d : ℕ) (hd : 0 < d) :
    ∃ e : Fin 3 → Fin d → Fin d → ℂ, IsMUBFamily e := by
  refine ⟨fun x k j => bv d x k j, fun x a a' => ?_, fun x x' hxx' a a' => ?_⟩
  · set W : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j k => bv d x k j with hW
    have h1 : W * Wᴴ = 1 := by
      ext j j'
      have := bv_complete d hd x j j'
      simp only [hW, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply]
      rw [← this]
    have h2 : Wᴴ * W = 1 := mul_eq_one_comm.mp h1
    have := congrFun (congrFun h2 a) a'
    simp only [hW, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply] at this
    simp only [dotProduct, Pi.star_apply]
    rw [this]
  · have h := bv_cross_e d hd x x' hxx' a a'
    have e : star (fun j => bv d x a j) ⬝ᵥ (fun j => bv d x' a' j) =
        star (∑ j, bv d x a j * star (bv d x' a' j)) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    rw [e, norm_star, h]

end MaxEnt3

namespace MUB4

/-- `1, -1, i, -i` in `ℤ[i]`. -/
def p1 : GaussianInt := ⟨1, 0⟩
def m1 : GaussianInt := ⟨-1, 0⟩
def pI : GaussianInt := ⟨0, 1⟩
def mI : GaussianInt := ⟨0, -1⟩

/-- Doubled vectors of three further bases of `ℂ⁴` (`X⊗X`, `Y⊗Y` and an entangled basis). -/
def gv : Fin 3 → Fin 4 → Fin 4 → GaussianInt :=
  ![![![p1, p1, p1, p1], ![p1, m1, p1, m1], ![p1, p1, m1, m1], ![p1, m1, m1, p1]],
    ![![p1, pI, pI, m1], ![p1, mI, pI, p1], ![p1, pI, mI, p1], ![p1, mI, mI, m1]],
    ![![p1, pI, p1, mI], ![p1, pI, m1, pI], ![p1, mI, p1, pI], ![p1, mI, m1, mI]]]

lemma gv_orth : ∀ x a a', ∑ j, star (gv x a j) * gv x a' j = if a = a' then 4 else 0 := by
  decide

lemma gv_cross : ∀ x x' : Fin 3, x ≠ x' → ∀ a a',
    (∑ j, star (gv x a j) * gv x' a' j).norm = 4 := by
  decide

lemma gv_unit : ∀ x a j, (gv x a j).norm = 1 := by
  decide

lemma half_prod (g g' : GaussianInt) :
    star ((g : ℂ) / 2) * ((g' : ℂ) / 2) = ((star g * g' : GaussianInt) : ℂ) / 4 := by
  rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_star, star_div₀]
  have : star (2 : ℂ) = 2 := by simp
  rw [this, Complex.star_def]
  ring

lemma sum_half (g g' : Fin 4 → GaussianInt) :
    ∑ j, star ((g j : ℂ) / 2) * ((g' j : ℂ) / 2) =
      ((∑ j, star (g j) * g' j : GaussianInt) : ℂ) / 4 := by
  simp only [half_prod, ← Finset.sum_div]
  rw [map_sum]

lemma normSq_coe (z : GaussianInt) : ‖(z : ℂ)‖ ^ 2 = (z.norm : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, GaussianInt.intCast_real_norm]

/-- Four mutually unbiased bases of `ℂ⁴`. -/
noncomputable def e4 (x : Fin 4) (a : Fin 4) (j : Fin 4) : ℂ :=
  if h : x.val = 0 then (if j = a then 1 else 0) else ((gv ⟨x.val - 1, by omega⟩ a j : ℂ) / 2)

theorem mub4 : IsMUBFamily e4 := by
  refine ⟨fun x a a' => ?_, fun x x' hxx' a a' => ?_⟩
  · by_cases hx : x.val = 0
    · simp only [e4, dif_pos hx, dotProduct, Pi.star_apply]
      by_cases h : a = a'
      · subst h; simp [Finset.sum_ite_eq']
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j = a
        · subst hj; simp [h]
        · simp [hj]
    · simp only [e4, dif_neg hx, dotProduct, Pi.star_apply]
      rw [sum_half (fun j => gv ⟨x.val - 1, by omega⟩ a j) (fun j => gv ⟨x.val - 1, by omega⟩ a' j)]
      rw [gv_orth]
      split_ifs
      · rw [show ((4 : GaussianInt) : ℂ) = 4 from map_ofNat GaussianInt.toComplex 4]; norm_num
      · simp
  · have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    by_cases hx : x.val = 0
    · have hx' : x'.val ≠ 0 := fun h => hxx' (Fin.ext (by omega))
      have e : star (e4 x a) ⬝ᵥ e4 x' a' = (gv ⟨x'.val - 1, by omega⟩ a' a : ℂ) / 2 := by
        simp only [e4, dif_pos hx, dif_neg hx', dotProduct, Pi.star_apply]
        rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [e, norm_div, div_pow, normSq_coe, gv_unit]
      simp; norm_num
    · by_cases hx' : x'.val = 0
      · have e : star (e4 x a) ⬝ᵥ e4 x' a' = star ((gv ⟨x.val - 1, by omega⟩ a a' : ℂ) / 2) := by
          simp only [e4, dif_neg hx, dif_pos hx', dotProduct, Pi.star_apply]
          rw [Finset.sum_eq_single a']
          · simp
          · intro j _ hj; simp [hj]
          · simp
        rw [e, norm_star, norm_div, div_pow, normSq_coe, gv_unit]
        simp; norm_num
      · simp only [e4, dif_neg hx, dif_neg hx', dotProduct, Pi.star_apply]
        rw [sum_half (fun j => gv ⟨x.val - 1, by omega⟩ a j) (fun j => gv ⟨x'.val - 1, by omega⟩ a' j)]
        have hne : (⟨x.val - 1, by omega⟩ : Fin 3) ≠ ⟨x'.val - 1, by omega⟩ := by
          intro h
          apply hxx'
          have := congrArg Fin.val h
          simp at this
          exact Fin.ext (by omega)
        rw [norm_div, div_pow, normSq_coe, gv_cross _ _ hne]
        simp; norm_num

end MUB4

namespace R1Aux

lemma sqrt4 : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma le_sqrt_of_sq {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) : x ≤ Real.sqrt y := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt y := Real.sqrt_le_sqrt h

end R1Aux

open R1Aux in
/-- Result 1 (arXiv:2604.26605v1, p. 6). -/
theorem solution (d : ℕ) (hd : 3 ≤ d) :
    ∃ lam : Fin d → ℝ, IsSchmidtCoeffs lam ∧ (∀ i, 0 < lam i) ∧ (∃ i, lam i ≠ 1 / (d : ℝ)) ∧
      IsFullyNonlocalState (pureState (schmidtVec lam)) := by
  rcases (show d = 3 ∨ d = 4 ∨ 5 ≤ d by omega) with h3 | h4 | h5
  · -- `d = 3`: Appendix F
    subst h3
    set lam : Fin 3 → ℝ := ![33 / 100, 33 / 100, 34 / 100] with hl
    have hlam : IsSchmidtCoeffs lam :=
      ⟨fun i => by fin_cases i <;> norm_num [hl], by simp [hl, Fin.sum_univ_three]; norm_num⟩
    refine ⟨lam, hlam, fun i => by fin_cases i <;> norm_num [hl], ⟨0, by norm_num [hl]⟩, ?_⟩
    apply result_appF_qutrit lam hlam
    have h1 : 33 / 100 ≤ lamMin lam := le_ciInf fun i => by fin_cases i <;> norm_num [hl]
    have h2 : (1606 / 100 : ℝ) ≤ Real.sqrt 259 := le_sqrt_of_sq (by norm_num) (by norm_num)
    linarith
  · -- `d = 4`: four mutually unbiased bases
    subst h4
    set lam : Fin 4 → ℝ := ![26 / 100, 24 / 100, 25 / 100, 25 / 100] with hl
    have hlam : IsSchmidtCoeffs lam :=
      ⟨fun i => by fin_cases i <;> norm_num [hl], by simp [hl, Fin.sum_univ_four]; norm_num⟩
    refine ⟨lam, hlam, fun i => by fin_cases i <;> norm_num [hl], ⟨0, by norm_num [hl]⟩, ?_⟩
    apply (theorem_3 4 4 (by norm_num) ⟨MUB4.e4, MUB4.mub4⟩ lam hlam).2
    have hmax : lamMax lam ≤ 26 / 100 := ciSup_le fun i => by fin_cases i <;> norm_num [hl]
    have hmin : 24 / 100 ≤ lamMin lam := le_ciInf fun i => by fin_cases i <;> norm_num [hl]
    have e1 : (((4 : ℕ) : ℝ) - 2) / (2 * ((4 : ℕ) : ℝ) - 2) = 1 / 3 := by norm_num
    have e2 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by rw [Nat.cast_ofNat]; exact sqrt4
    rw [e1, e2]
    refine max_le ?_ ?_
    · exact Real.sqrt_le_sqrt (by linarith)
    · have : (52 / 100 : ℝ) ≤ Real.sqrt (1 / 3) := le_sqrt_of_sq (by norm_num) (by norm_num)
      have e3 : ((4 : ℕ) : ℝ) = 4 := by norm_num
      rw [e3]
      linarith
  · -- `d ≥ 5`: three mutually unbiased bases
    have hd0 : 0 < d := by omega
    have hdR : (5 : ℝ) ≤ d := by exact_mod_cast h5
    have hdpos : (0 : ℝ) < d := by linarith
    set i0 : Fin d := ⟨0, hd0⟩ with hi0
    set i1 : Fin d := ⟨1, by omega⟩ with hi1
    have h01 : i0 ≠ i1 := by rw [hi0, hi1]; intro h; simp [Fin.ext_iff] at h
    set c : ℝ := 1 / (100 * d) with hc
    have hcpos : 0 < c := by positivity
    set lam : Fin d → ℝ := fun i => 1 / d + (if i = i0 then c else 0) - (if i = i1 then c else 0)
      with hl
    have hlo : ∀ i, 1 / d - c ≤ lam i := by
      intro i; simp only [hl]; split_ifs <;> linarith
    have hhi : ∀ i, lam i ≤ 1 / d + c := by
      intro i; simp only [hl]; split_ifs <;> linarith
    have hlow : 0 < 1 / (d : ℝ) - c := by
      rw [hc]; field_simp; linarith
    have hsum : ∑ i, lam i = 1 := by
      simp only [hl, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring
    have hlam : IsSchmidtCoeffs lam := ⟨fun i => le_of_lt (lt_of_lt_of_le hlow (hlo i)), hsum⟩
    refine ⟨lam, hlam, fun i => lt_of_lt_of_le hlow (hlo i), ⟨i0, ?_⟩, ?_⟩
    · show lam i0 ≠ 1 / d
      simp only [hl, if_neg h01, eq_self_iff_true, if_true, ite_true]
      linarith
    apply (theorem_3 d 3 (by norm_num) (MaxEnt3.mub3 d hd0) lam hlam).2
    haveI : Nonempty (Fin d) := ⟨i0⟩
    have hmax : lamMax lam ≤ 1 / d + c := ciSup_le hhi
    have hmin : 1 / d - c ≤ lamMin lam := le_ciInf hlo
    have e1 : (((3 : ℕ) : ℝ) - 2) / (2 * ((3 : ℕ) : ℝ) - 2) = 1 / 4 := by norm_num
    have e2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e1, e2]
    refine max_le ?_ ?_
    · have hq : 1 / (d : ℝ) + c ≤ 1 / 4 := by
        rw [hc]
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by norm_num)]
        nlinarith
      calc Real.sqrt (lamMax lam) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (by linarith)
        _ = 1 / 2 := e2
    · set s := Real.sqrt d with hs
      have hss : s * s = d := Real.mul_self_sqrt (by linarith)
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs22 : 22 / 10 ≤ s := by nlinarith
      have hds : 0 ≤ (d : ℝ) - s := by nlinarith
      have key : 1 / 2 ≤ ((d : ℝ) - s) * (1 / d - c) := by
        rw [hc]
        have : ((d : ℝ) - s) * (1 / d - 1 / (100 * d)) = 99 * ((d : ℝ) - s) / (100 * d) := by
          field_simp; ring
        rw [this, le_div_iff₀ (by positivity)]
        nlinarith
      have := mul_le_mul_of_nonneg_left hmin hds
      linarith
