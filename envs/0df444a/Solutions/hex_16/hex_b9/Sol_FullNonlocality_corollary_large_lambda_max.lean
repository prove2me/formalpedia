-- Prove2me | solution 1 for FullNonlocality.corollary_large_lambda_max
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:46:06.31424+00:00
-- url     : https://prove2.me/submissions/17b4525c-5ca8-4b1b-8a2b-91e226dffb3b

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_65.hex_a5.Def_FullNonlocality_IsMUBFamily
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt
import Theorems.hex_97.hex_37.Thm_FullNonlocality_theorem_3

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

namespace PMUB

open Chirp MaxEnt3

/-- The quadratic phase exponent `2 (c x² + a x)`. -/
def qe (c a x : ℤ) : ℤ := 2 * (c * x ^ 2 + a * x)

lemma qe_periodic (d : ℕ) (hd : d ≠ 0) (c a x t : ℤ) :
    zeta d ^ qe c a (x + d * t) = zeta d ^ qe c a x := by
  have : qe c a (x + d * t) = qe c a x + 2 * (d : ℤ) * (2 * c * x * t + c * d * t ^ 2 + a * t) := by
    unfold qe; ring
  rw [this, zeta_periodic d hd]

/-- Quadratic Gauss sums have modulus `√p`. -/
lemma quad_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (c a : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    (∑ j : Fin p, zeta p ^ qe c a j) * star (∑ j : Fin p, zeta p ^ qe c a j) = p := by
  have hd : 0 < p := hp.pos
  have : NeZero p := ⟨hd.ne'⟩
  rw [star_sum, Finset.sum_mul_sum]
  simp only [star_zeta_zpow]
  rw [Finset.sum_comm]
  have hshift : ∀ j' : Fin p, ∑ j : Fin p, zeta p ^ qe c a j * zeta p ^ (-qe c a j') =
      ∑ t : Fin p, zeta p ^ (2 * (c * (t : ℤ) ^ 2 + a * t)) *
        zeta p ^ (2 * (2 * c * (t : ℤ)) * j') := by
    intro j'
    rw [← Fintype.sum_equiv (Equiv.addLeft j')
      (fun t => zeta p ^ qe c a (((j' + t : Fin p) : ℕ) : ℤ) * zeta p ^ (-qe c a j')) _
      (fun t => rfl)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [fin_add_val, qe_periodic p hd.ne', ← zpow_add₀ (zeta_ne_zero p),
      ← zpow_add₀ (zeta_ne_zero p)]
    congr 1
    unfold qe
    ring
  simp only [hshift]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, geom p hd]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin p)]
  · simp
  · intro t _ ht
    rw [if_neg, mul_zero]
    intro hdiv
    apply ht
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h1 : (t : ℕ) < p := t.isLt
    rcases hpZ.dvd_or_dvd hdiv with h2 | h3
    · rcases hpZ.dvd_or_dvd h2 with h4 | h5
      · exfalso
        have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h4
        have h22 : 2 ≤ p := hp.two_le
        omega
      · exact absurd h5 hc
    · have h3' : (t : ℕ) = 0 := by
        have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity) (by exact_mod_cast h1) h3
        exact_mod_cast this
      exact Fin.ext h3'
  · simp

/-- `p + 1` mutually unbiased bases for an odd prime `p`: the quadratic bases
`x ∈ {0,…,p−1}` and the standard basis `x = p`. -/
noncomputable def pm (p : ℕ) (x : Fin (p + 1)) (a j : Fin p) : ℂ :=
  if x.val = p then (if j = a then 1 else 0)
  else (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * zeta p ^ qe x a j

lemma pm_norm (p : ℕ) (hp : 0 < p) (x : Fin (p + 1)) (hx : x.val ≠ p) (a j : Fin p) :
    ‖pm p x a j‖ ^ 2 = 1 / (p : ℝ) := by
  simp only [pm, if_neg hx]
  rw [norm_mul, mul_pow, norm_zeta_zpow, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  ring

theorem pm_mub (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ e : Fin (p + 1) → Fin p → Fin p → ℂ, IsMUBFamily e := by
  have hd : 0 < p := hp.pos
  have h := inv_sqrt_sq p hd
  have hs := star_inv_sqrt p
  have hdC : (p : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨pm p, fun x a a' => ?_, fun x x' hxx' a a' => ?_⟩
  · by_cases hx : x.val = p
    · simp only [pm, if_pos hx, dotProduct, Pi.star_apply]
      by_cases hh : a = a'
      · subst hh; simp [Finset.sum_ite_eq']
      · rw [if_neg hh]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j = a
        · subst hj; simp [hh]
        · simp [hj]
    · simp only [pm, if_neg hx, dotProduct, Pi.star_apply, star_mul', hs, star_zeta_zpow]
      have e : ∀ j : Fin p, (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * zeta p ^ (-qe x a j) *
          ((((Real.sqrt p)⁻¹ : ℝ) : ℂ) * zeta p ^ qe x a' j) =
          1 / (p : ℂ) * zeta p ^ (2 * ((a' : ℤ) - a) * (j : ℤ)) := by
        intro j
        rw [mul_mul_mul_comm, h, ← zpow_add₀ (zeta_ne_zero p)]
        congr 2; unfold qe; ring
      simp only [e, ← Finset.mul_sum, geom p hd, dvd_sub_iff_eq]
      by_cases hh : a = a'
      · subst hh; simp; field_simp
      · rw [if_neg (Ne.symm hh), if_neg hh, mul_zero]
  · -- cross terms
    by_cases hx : x.val = p
    · have hx' : x'.val ≠ p := fun h' => hxx' (Fin.ext (by omega))
      have e : star (pm p x a) ⬝ᵥ pm p x' a' = pm p x' a' a := by
        simp only [pm, if_pos hx, dotProduct, Pi.star_apply]
        rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [e, pm_norm p hd x' hx']
    · by_cases hx' : x'.val = p
      · have e : star (pm p x a) ⬝ᵥ pm p x' a' = star (pm p x a a') := by
          simp only [pm, if_pos hx', dotProduct, Pi.star_apply]
          rw [Finset.sum_eq_single a']
          · simp
          · intro j _ hj; simp [hj]
          · simp
        rw [e, norm_star, pm_norm p hd x hx]
      · simp only [pm, if_neg hx, if_neg hx', dotProduct, Pi.star_apply, star_mul', hs,
          star_zeta_zpow]
        have e : ∀ j : Fin p, (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * zeta p ^ (-qe x a j) *
            ((((Real.sqrt p)⁻¹ : ℝ) : ℂ) * zeta p ^ qe x' a' j) =
            1 / (p : ℂ) * zeta p ^ qe ((x' : ℤ) - x) ((a' : ℤ) - a) j := by
          intro j
          rw [mul_mul_mul_comm, h, ← zpow_add₀ (zeta_ne_zero p)]
          congr 2; unfold qe; ring
        simp only [e, ← Finset.mul_sum]
        have hc : ¬ (p : ℤ) ∣ ((x' : ℤ) - x) := by
          intro hdvd
          apply hxx'
          have h1 : (x : ℕ) < p := by omega
          have h2 : (x' : ℕ) < p := by omega
          obtain ⟨k, hk⟩ := hdvd
          have : k = 0 := by
            by_contra hk0
            rcases lt_or_gt_of_ne hk0 with h3 | h3
            · have : (p : ℤ) * k ≤ -p := by nlinarith
              omega
            · have : (p : ℤ) * k ≥ p := by nlinarith
              omega
          subst this
          exact Fin.ext (by omega)
        have hq := quad_sq p hp hp2 ((x' : ℤ) - x) ((a' : ℤ) - a) hc
        have hS : ‖∑ j : Fin p, zeta p ^ qe ((x' : ℤ) - x) ((a' : ℤ) - a) j‖ ^ 2 = p := by
          have h1 : (Complex.normSq (∑ j : Fin p, zeta p ^ qe ((x' : ℤ) - x) ((a' : ℤ) - a) j) : ℂ)
              = p := by
            rw [← Complex.mul_conj]; exact hq
          rw [← Complex.normSq_eq_norm_sq]
          exact_mod_cast h1
        rw [norm_mul, mul_pow, hS, norm_div, norm_one, Complex.norm_natCast]
        have hpR : (0 : ℝ) < p := by exact_mod_cast hd
        field_simp

end PMUB

namespace MUB8

def p1 : GaussianInt := ⟨1, 0⟩
def m1 : GaussianInt := ⟨-1, 0⟩
def pI : GaussianInt := ⟨0, 1⟩
def mI : GaussianInt := ⟨0, -1⟩

/-- Vectors (times `√8`) of eight bases of `ℂ⁸` mutually unbiased with each other and with the
standard basis (stabilizer bases `{(a, S a)}` for eight symmetric `S` over `𝔽₂`). -/
def g8 : Fin 8 → Fin 8 → Fin 8 → GaussianInt :=
  ![![![p1, p1, p1, p1, p1, p1, p1, p1], ![p1, m1, p1, m1, p1, m1, p1, m1], ![p1, p1, m1, m1, p1, p1, m1, m1], ![p1, m1, m1, p1, p1, m1, m1, p1], ![p1, p1, p1, p1, m1, m1, m1, m1], ![p1, m1, p1, m1, m1, p1, m1, p1], ![p1, p1, m1, m1, m1, m1, p1, p1], ![p1, m1, m1, p1, m1, p1, p1, m1]],
    ![![p1, p1, pI, pI, p1, m1, pI, mI], ![p1, m1, pI, mI, p1, p1, pI, pI], ![p1, p1, mI, mI, p1, m1, mI, pI], ![p1, m1, mI, pI, p1, p1, mI, mI], ![p1, p1, pI, pI, m1, p1, mI, pI], ![p1, m1, pI, mI, m1, m1, mI, mI], ![p1, p1, mI, mI, m1, p1, pI, mI], ![p1, m1, mI, pI, m1, m1, pI, pI]],
    ![![p1, pI, pI, m1, p1, pI, mI, p1], ![p1, mI, pI, p1, p1, mI, mI, m1], ![p1, pI, mI, p1, p1, pI, pI, m1], ![p1, mI, mI, m1, p1, mI, pI, p1], ![p1, pI, pI, m1, m1, mI, pI, m1], ![p1, mI, pI, p1, m1, pI, pI, p1], ![p1, pI, mI, p1, m1, mI, mI, p1], ![p1, mI, mI, m1, m1, pI, mI, m1]],
    ![![p1, pI, p1, pI, p1, mI, m1, pI], ![p1, mI, p1, mI, p1, pI, m1, mI], ![p1, pI, m1, mI, p1, mI, p1, mI], ![p1, mI, m1, pI, p1, pI, p1, pI], ![p1, pI, p1, pI, m1, pI, p1, mI], ![p1, mI, p1, mI, m1, mI, p1, pI], ![p1, pI, m1, mI, m1, pI, m1, pI], ![p1, mI, m1, pI, m1, mI, m1, mI]],
    ![![p1, pI, p1, mI, pI, m1, pI, p1], ![p1, mI, p1, pI, pI, p1, pI, m1], ![p1, pI, m1, pI, pI, m1, mI, m1], ![p1, mI, m1, mI, pI, p1, mI, p1], ![p1, pI, p1, mI, mI, p1, mI, m1], ![p1, mI, p1, pI, mI, m1, mI, p1], ![p1, pI, m1, pI, mI, p1, pI, p1], ![p1, mI, m1, mI, mI, m1, pI, m1]],
    ![![p1, pI, pI, p1, pI, p1, m1, mI], ![p1, mI, pI, m1, pI, m1, m1, pI], ![p1, pI, mI, m1, pI, p1, p1, pI], ![p1, mI, mI, p1, pI, m1, p1, mI], ![p1, pI, pI, p1, mI, m1, p1, pI], ![p1, mI, pI, m1, mI, p1, p1, mI], ![p1, pI, mI, m1, mI, m1, m1, mI], ![p1, mI, mI, p1, mI, p1, m1, pI]],
    ![![p1, p1, pI, mI, pI, pI, p1, m1], ![p1, m1, pI, pI, pI, mI, p1, p1], ![p1, p1, mI, pI, pI, pI, m1, p1], ![p1, m1, mI, mI, pI, mI, m1, m1], ![p1, p1, pI, mI, mI, mI, m1, p1], ![p1, m1, pI, pI, mI, pI, m1, m1], ![p1, p1, mI, pI, mI, mI, p1, m1], ![p1, m1, mI, mI, mI, pI, p1, p1]],
    ![![p1, p1, p1, m1, pI, mI, mI, mI], ![p1, m1, p1, p1, pI, pI, mI, pI], ![p1, p1, m1, p1, pI, mI, pI, pI], ![p1, m1, m1, m1, pI, pI, pI, mI], ![p1, p1, p1, m1, mI, pI, pI, pI], ![p1, m1, p1, p1, mI, mI, pI, mI], ![p1, p1, m1, p1, mI, pI, mI, mI], ![p1, m1, m1, m1, mI, mI, mI, pI]]]

lemma g8_orth : ∀ x a a', ∑ j, star (g8 x a j) * g8 x a' j = if a = a' then 8 else 0 := by
  decide

lemma g8_cross : ∀ x x' : Fin 8, x ≠ x' → ∀ a a',
    (∑ j, star (g8 x a j) * g8 x' a' j).norm = 8 := by
  decide

lemma g8_unit : ∀ x a j, (g8 x a j).norm = 1 := by
  decide


lemma s8_mul : (Real.sqrt 8 : ℂ) * (Real.sqrt 8 : ℂ) = 8 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma s8_ne : (Real.sqrt 8 : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]; positivity

lemma prod8 (g g' : GaussianInt) :
    star ((g : ℂ) / (Real.sqrt 8 : ℂ)) * ((g' : ℂ) / (Real.sqrt 8 : ℂ)) =
      ((star g * g' : GaussianInt) : ℂ) / 8 := by
  rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_star, star_div₀]
  have : star (Real.sqrt 8 : ℂ) = (Real.sqrt 8 : ℂ) := Complex.conj_ofReal _
  rw [this, Complex.star_def, div_mul_div_comm, s8_mul]

lemma sum8 (g g' : Fin 8 → GaussianInt) :
    ∑ j, star ((g j : ℂ) / (Real.sqrt 8 : ℂ)) * ((g' j : ℂ) / (Real.sqrt 8 : ℂ)) =
      ((∑ j, star (g j) * g' j : GaussianInt) : ℂ) / 8 := by
  simp only [prod8, ← Finset.sum_div]
  rw [map_sum]

lemma normSq_coe (z : GaussianInt) : ‖(z : ℂ)‖ ^ 2 = (z.norm : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, GaussianInt.intCast_real_norm]

lemma norm_s8 : ‖(Real.sqrt 8 : ℂ)‖ ^ 2 = 8 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]

/-- Nine mutually unbiased bases of `ℂ⁸`. -/
noncomputable def e8 (x : Fin 9) (a j : Fin 8) : ℂ :=
  if h : x.val = 0 then (if j = a then 1 else 0)
  else ((g8 ⟨x.val - 1, by omega⟩ a j : ℂ) / (Real.sqrt 8 : ℂ))

theorem mub8 : IsMUBFamily e8 := by
  refine ⟨fun x a a' => ?_, fun x x' hxx' a a' => ?_⟩
  · by_cases hx : x.val = 0
    · simp only [e8, dif_pos hx, dotProduct, Pi.star_apply]
      by_cases h : a = a'
      · subst h; simp [Finset.sum_ite_eq']
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j = a
        · subst hj; simp [h]
        · simp [hj]
    · simp only [e8, dif_neg hx, dotProduct, Pi.star_apply]
      rw [sum8 (fun j => g8 ⟨x.val - 1, by omega⟩ a j) (fun j => g8 ⟨x.val - 1, by omega⟩ a' j)]
      rw [g8_orth]
      split_ifs
      · rw [show ((8 : GaussianInt) : ℂ) = 8 from map_ofNat GaussianInt.toComplex 8]; norm_num
      · simp
  · by_cases hx : x.val = 0
    · have hx' : x'.val ≠ 0 := fun h => hxx' (Fin.ext (by omega))
      have e : star (e8 x a) ⬝ᵥ e8 x' a' =
          (g8 ⟨x'.val - 1, by omega⟩ a' a : ℂ) / (Real.sqrt 8 : ℂ) := by
        simp only [e8, dif_pos hx, dif_neg hx', dotProduct, Pi.star_apply]
        rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [e, norm_div, div_pow, normSq_coe, g8_unit, norm_s8]
      simp
    · by_cases hx' : x'.val = 0
      · have e : star (e8 x a) ⬝ᵥ e8 x' a' =
            star ((g8 ⟨x.val - 1, by omega⟩ a a' : ℂ) / (Real.sqrt 8 : ℂ)) := by
          simp only [e8, dif_neg hx, dif_pos hx', dotProduct, Pi.star_apply]
          rw [Finset.sum_eq_single a']
          · simp
          · intro j _ hj; simp [hj]
          · simp
        rw [e, norm_star, norm_div, div_pow, normSq_coe, g8_unit, norm_s8]
        simp
      · simp only [e8, dif_neg hx, dif_neg hx', dotProduct, Pi.star_apply]
        rw [sum8 (fun j => g8 ⟨x.val - 1, by omega⟩ a j) (fun j => g8 ⟨x'.val - 1, by omega⟩ a' j)]
        have hne : (⟨x.val - 1, by omega⟩ : Fin 8) ≠ ⟨x'.val - 1, by omega⟩ := by
          intro h
          apply hxx'
          have := congrArg Fin.val h
          simp at this
          exact Fin.ext (by omega)
        rw [norm_div, div_pow, normSq_coe, g8_cross _ _ hne]
        simp; norm_num

end MUB8

namespace CorAux

/-- `d = 101` coefficients. -/
noncomputable def lam101 : Fin 101 → ℝ := fun j => if j.val = 0 then (67 / 100 : ℝ) else 33 / 10000
/-- `d = 8` coefficients. -/
noncomputable def lam8 : Fin 8 → ℝ := fun j => if j.val = 0 then (51 / 100 : ℝ) else 7 / 100

lemma sum_ite_zero (d : ℕ) (hd : 0 < d) (u w : ℝ) :
    ∑ j : Fin d, (if j.val = 0 then u else w) = u + (d - 1) * w := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
  rw [if_pos rfl]
  have : ∀ j ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), (if j.val = 0 then u else w) = w := by
    intro j hj
    have : j ≠ ⟨0, hd⟩ := Finset.ne_of_mem_erase hj
    rw [if_neg (fun h => this (Fin.ext h))]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
  simp; ring

lemma hlam101 : IsSchmidtCoeffs lam101 := by
  refine ⟨fun j => by simp only [lam101]; split_ifs <;> norm_num, ?_⟩
  simp only [lam101]; rw [sum_ite_zero 101 (by norm_num)]; norm_num

lemma hlam8 : IsSchmidtCoeffs lam8 := by
  refine ⟨fun j => by simp only [lam8]; split_ifs <;> norm_num, ?_⟩
  simp only [lam8]; rw [sum_ite_zero 8 (by norm_num)]; norm_num

lemma max101 : lamMax lam101 = 67 / 100 := by
  apply le_antisymm
  · exact ciSup_le fun j => by simp only [lam101]; split_ifs <;> norm_num
  · have h0 : lam101 ⟨0, by norm_num⟩ = 67 / 100 := by simp [lam101]
    rw [lamMax, ← h0]
    exact le_ciSup (Finite.bddAbove_range lam101) (⟨0, by norm_num⟩ : Fin 101)

lemma min101 : lamMin lam101 = 33 / 10000 := by
  apply le_antisymm
  · have h0 : lam101 ⟨1, by norm_num⟩ = 33 / 10000 := by simp [lam101]
    rw [lamMin, ← h0]
    exact ciInf_le (Finite.bddBelow_range lam101) (⟨1, by norm_num⟩ : Fin 101)
  · exact le_ciInf fun j => by simp only [lam101]; split_ifs <;> norm_num

lemma max8 : lamMax lam8 ≤ 51 / 100 :=
  ciSup_le fun j => by simp only [lam8]; split_ifs <;> norm_num

lemma min8 : lamMin lam8 = 7 / 100 := by
  apply le_antisymm
  · have h0 : lam8 ⟨1, by norm_num⟩ = 7 / 100 := by simp [lam8]
    rw [lamMin, ← h0]
    exact ciInf_le (Finite.bddBelow_range lam8) (⟨1, by norm_num⟩ : Fin 8)
  · exact le_ciInf fun j => by simp only [lam8]; split_ifs <;> norm_num

lemma fnl101 : IsFullyNonlocalState (pureState (schmidtVec lam101)) := by
  have hM : ∃ e : Fin 102 → Fin 101 → Fin 101 → ℂ, IsMUBFamily e :=
    PMUB.pm_mub 101 (by norm_num) (by norm_num)
  apply (theorem_3 101 102 (by norm_num) hM lam101 hlam101).1
  rw [max101, min101]
  set s := Real.sqrt ((101 : ℕ) : ℝ) with hs
  have hss : s * s = 101 := by rw [hs, Real.mul_self_sqrt (by positivity)]; norm_num
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 100498 / 10000 ≤ s := by nlinarith
  have hs2 : s ≤ 100499 / 10000 := by nlinarith
  push_cast
  nlinarith

lemma fnl8 : IsFullyNonlocalState (pureState (schmidtVec lam8)) := by
  apply (theorem_3 8 9 (by norm_num) ⟨MUB8.e8, MUB8.mub8⟩ lam8 hlam8).1
  rw [min8]
  have hm := max8
  set s := Real.sqrt ((8 : ℕ) : ℝ) with hs
  have hss : s * s = 8 := by rw [hs, Real.mul_self_sqrt (by positivity)]; norm_num
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 2828 / 1000 ≤ s := by nlinarith
  have hs2 : s ≤ 28285 / 10000 := by nlinarith
  push_cast
  nlinarith

end CorAux

open CorAux in
/-- Corollary (Sec. V) (arXiv:2604.26605v1, p. 6). -/
theorem solution :
    (∃ (d : ℕ) (lam : Fin d → ℝ), IsSchmidtCoeffs lam ∧ 1 / 2 < lamMax lam ∧
      IsFullyNonlocalState (pureState (schmidtVec lam))) ∧
    IsFullyNonlocalState (pureState (schmidtVec
      (fun j : Fin 8 => if j.val = 0 then (51 / 100 : ℝ) else 7 / 100))) ∧
    IsFullyNonlocalState (pureState (schmidtVec
      (fun j : Fin 101 => if j.val = 0 then (67 / 100 : ℝ) else 33 / 10000))) := by
  refine ⟨⟨101, lam101, hlam101, by rw [max101]; norm_num, fnl101⟩, fnl8, fnl101⟩
