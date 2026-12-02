-- Prove2me | solution 1 for SingleCopyMoments.Adaptive.spectral_path
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:27:20.35738+00:00
-- url     : https://prove2.me/submissions/b44fdde1-499a-452e-8f95-f32ea2b933bf

import Mathlib
import Definitions.hex_2d.hex_2d.Def_SingleCopyMoments_Adaptive_Ensemble

section
open Finset

namespace SCM.Dev.Path

noncomputable def phi (r : ℕ) (θ : ℝ) (j : Fin r) : ℝ := 2 * Real.pi * (j.val : ℝ) / (r : ℝ) + θ

lemma sum_exp (r : ℕ) (hr : 0 < r) (n : ℤ) (θ : ℝ) :
    ∑ j : Fin r, Complex.exp ((n : ℂ) * (phi r θ j : ℂ) * Complex.I) =
      if (r : ℤ) ∣ n then (r : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) else 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * n / r) with hζ
  have hterm : ∀ j : Fin r, Complex.exp ((n : ℂ) * (phi r θ j : ℂ) * Complex.I) =
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) * ζ ^ (j : ℕ) := by
    intro j
    rw [hζ, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [phi]
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) r]
  have hζr : ζ ^ r = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨n, ?_⟩
    field_simp
  split_ifs with hdvd
  · obtain ⟨c, rfl⟩ := hdvd
    have : ζ = 1 := by
      rw [hζ, Complex.exp_eq_one_iff]
      refine ⟨c, ?_⟩
      push_cast
      field_simp
    rw [this]
    simp [mul_comm]
  · have hne : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨m, hm⟩ := h
      apply hdvd
      refine ⟨m, ?_⟩
      have : (n : ℂ) = (r : ℂ) * m := by
        have h2 : (2 * Real.pi * Complex.I * n / r) = m * (2 * Real.pi * Complex.I) := hm
        field_simp at h2
        exact h2
      exact_mod_cast this
    rw [geom_sum_eq hne, hζr]
    simp

lemma pow_formula (φ : ℝ) (k : ℕ) :
    (((1 + Real.cos φ : ℝ) : ℂ)) ^ k = (1 / 2 : ℂ) ^ k *
      ∑ m ∈ range (2 * k + 1), ((Nat.choose (2 * k) m : ℕ) : ℂ) *
        Complex.exp ((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ) * Complex.I) := by
  set z : ℂ := Complex.exp ((φ : ℂ) * Complex.I) with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hcos : ((1 + Real.cos φ : ℝ) : ℂ) = (z + 1) ^ 2 / (2 * z) := by
    push_cast
    have e : Complex.exp (-(φ : ℂ) * Complex.I) = z⁻¹ := by
      rw [hz, ← Complex.exp_neg]; congr 1; ring
    rw [Complex.cos, e]
    have e2 : Complex.exp ((φ : ℂ) * Complex.I) = z := hz.symm
    rw [e2]
    field_simp
    ring
  rw [hcos, div_pow, ← pow_mul, add_pow]
  have hm : ∀ m ∈ range (2 * k + 1), z ^ m * 1 ^ (2 * k - m) * ((Nat.choose (2 * k) m : ℕ) : ℂ) / (2 * z) ^ k =
      (1 / 2 : ℂ) ^ k * (((Nat.choose (2 * k) m : ℕ) : ℂ) *
        Complex.exp ((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ) * Complex.I)) := by
    intro m _
    have : Complex.exp ((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ) * Complex.I) = z ^ m / z ^ k := by
      rw [hz, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [this, mul_pow]
    simp only [one_pow, mul_one]
    field_simp
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [Finset.sum_div, Finset.sum_congr rfl hm, ← Finset.mul_sum]

end SCM.Dev.Path
end

section
open Finset
open SingleCopyMoments.Adaptive

namespace SCM.Dev.Path

lemma moment_C (r k : ℕ) (hr : 0 < r) (θ : ℝ) :
    (spectralMoment r k θ : ℂ) = (1 / (r : ℂ)) ^ k * (1 / 2 : ℂ) ^ k *
      ∑ m ∈ range (2 * k + 1), ((Nat.choose (2 * k) m : ℕ) : ℂ) *
        (if (r : ℤ) ∣ ((m : ℤ) - k) then
          (r : ℂ) * Complex.exp ((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) else 0) := by
  have hw : ∀ j : Fin r, ((spectralWeight r θ j ^ k : ℝ) : ℂ) = (1 / (r : ℂ)) ^ k *
      ((1 / 2 : ℂ) ^ k * ∑ m ∈ range (2 * k + 1), ((Nat.choose (2 * k) m : ℕ) : ℂ) *
        Complex.exp ((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (phi r θ j : ℂ) * Complex.I)) := by
    intro j
    rw [← pow_formula]
    simp only [spectralWeight, phi]
    push_cast
    rw [← mul_pow]
    congr 1
    ring
  unfold spectralMoment
  rw [Complex.ofReal_sum]
  simp_rw [hw]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [mul_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum, sum_exp r hr]

lemma moment_const (r k : ℕ) (hr : 0 < r) (hk : k < r) (θ : ℝ) :
    spectralMoment r k θ = spectralMoment r k 0 := by
  have key : ∀ θ : ℝ, (spectralMoment r k θ : ℂ) = (1 / (r : ℂ)) ^ k * (1 / 2 : ℂ) ^ k *
      (((Nat.choose (2 * k) k : ℕ) : ℂ) * (r : ℂ)) := by
    intro θ
    rw [moment_C r k hr θ]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro m hm hmk
      have hmk' : (m : ℤ) - k ≠ 0 := by omega
      have : ¬ (r : ℤ) ∣ ((m : ℤ) - k) := by
        intro hd
        have := Int.eq_zero_of_abs_lt_dvd hd (by
          rw [abs_lt]; simp at hm; constructor <;> omega)
        exact hmk' this
      simp [this]
    · intro h; exfalso; apply h; simp; omega
  have h1 := key θ
  have h2 := key 0
  exact_mod_cast h1.trans h2.symm

lemma moment_gap_C (r t : ℕ) (hr : 2 ≤ r) (hrt : r ≤ t) (htr : t ≤ 2 * r - 2) (θ : ℝ) :
    (spectralMoment r t θ : ℂ) = (1 / (r : ℂ)) ^ t * (1 / 2 : ℂ) ^ t * (r : ℂ) *
      (((Nat.choose (2 * t) t : ℕ) : ℂ) + ((Nat.choose (2 * t) (t - r) : ℕ) : ℂ) *
        (Complex.exp (-((r : ℂ) * (θ : ℂ) * Complex.I)) + Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I))) := by
  have hr0 : 0 < r := by omega
  rw [moment_C r t hr0 θ]
  have hsub : ({t - r, t, t + r} : Finset ℕ) ⊆ range (2 * t + 1) := by
    intro m hm
    simp at hm ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · have h1 : t - r ≠ t := by omega
    have h2 : t - r ≠ t + r := by omega
    have h3 : t ≠ t + r := by omega
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
    have e1 : (((t - r : ℕ) : ℤ) - t) = -(r : ℤ) := by omega
    have e3 : (((t + r : ℕ) : ℤ) - t) = (r : ℤ) := by omega
    have hch : Nat.choose (2 * t) (t + r) = Nat.choose (2 * t) (t - r) := by
      rw [← Nat.choose_symm (by omega : t + r ≤ 2 * t)]
      congr 1; omega
    rw [hch]
    simp only [e1, e3, dvd_neg, dvd_refl, dvd_zero, if_true, sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
      Int.cast_neg, Int.cast_natCast, zero_add, Complex.ofReal_zero]
    push_cast
    ring_nf
  · intro m hm hnm
    have hmr : m ≤ 2 * t := by simp at hm; omega
    have : ¬ (r : ℤ) ∣ ((m : ℤ) - t) := by
      intro hd
      obtain ⟨c, hc⟩ := hd
      have hc1 : c < 2 := by
        by_contra hcc
        push Not at hcc
        have : (r : ℤ) * 2 ≤ r * c := by nlinarith
        have : (2 * r : ℤ) ≤ (t : ℤ) := by omega
        omega
      have hc2 : -2 < c := by
        by_contra hcc
        push Not at hcc
        have : (r : ℤ) * c ≤ r * (-2) := by nlinarith
        omega
      have : c = -1 ∨ c = 0 ∨ c = 1 := by omega
      apply hnm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases this with rfl | rfl | rfl
      · left; omega
      · right; left; omega
      · right; right; omega
    simp [this]

end SCM.Dev.Path
end

section
open Finset
open SingleCopyMoments.Adaptive

namespace SCM.Dev.Path

lemma gap_eq (r t : ℕ) (hr : 2 ≤ r) (hrt : r ≤ t) (htr : t ≤ 2 * r - 2) :
    spectralMoment r t 0 - spectralMoment r t (Real.pi / r) = spectralGap r t := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  have h0 := moment_gap_C r t (by omega) hrt htr 0
  have h1 := moment_gap_C r t (by omega) hrt htr (Real.pi / r)
  have e1 : Complex.exp (-((r : ℂ) * ((Real.pi / r : ℝ) : ℂ) * Complex.I)) = -1 := by
    have : (r : ℂ) * ((Real.pi / r : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
      push_cast; field_simp
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have e2 : Complex.exp ((r : ℂ) * ((Real.pi / r : ℝ) : ℂ) * Complex.I) = -1 := by
    have : (r : ℂ) * ((Real.pi / r : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]
  rw [e1, e2] at h1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero] at h0
  have key : ((spectralMoment r t 0 - spectralMoment r t (Real.pi / r) : ℝ) : ℂ) =
      ((4 * (1 / (r : ℝ)) ^ t * (1 / 2 : ℝ) ^ t * r * (Nat.choose (2 * t) (t - r) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rw [h0, h1]
    ring
  have key' := Complex.ofReal_injective key
  rw [key']
  unfold spectralGap
  have a1 : (2 : ℝ) ^ (2 - (t : ℤ)) = 4 * (1 / 2 : ℝ) ^ t := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, one_div, inv_pow, div_eq_mul_inv]; norm_num
  have a2 : (r : ℝ) ^ (1 - (t : ℤ)) = (1 / (r : ℝ)) ^ t * r := by
    rw [zpow_sub₀ hr0, zpow_natCast, zpow_one, one_div, inv_pow]; field_simp
  rw [a1, a2]; ring

lemma gap_pos (r t : ℕ) (hr : 2 ≤ r) (hrt : r ≤ t) : 0 < spectralGap r t := by
  unfold spectralGap
  have : (0 : ℝ) < (Nat.choose (2 * t) (t - r) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h2 : (0 : ℝ) < (r : ℝ) := by positivity
  positivity

lemma w_hasDeriv (r : ℕ) (hr : 0 < r) (j : Fin r) (u : ℝ) :
    HasDerivAt (fun u => spectralWeight r u j) (-(Real.sin (phi r u j)) / r) u := by
  have h := (((hasDerivAt_id u).const_add (2 * Real.pi * (j.val : ℝ) / (r : ℝ))).cos.const_add 1).div_const (r : ℝ)
  simp only [id] at h
  unfold spectralWeight phi
  have h2 : -Real.sin (2 * Real.pi * (j.val : ℝ) / (r : ℝ) + u) / (r : ℝ) =
      -Real.sin (2 * Real.pi * (j.val : ℝ) / (r : ℝ) + u) * 1 / (r : ℝ) := by ring
  rw [h2]
  exact h

lemma w_mem (r : ℕ) (hr : 0 < r) (θ : ℝ) (j : Fin r) :
    spectralWeight r θ j ∈ Set.Icc (0 : ℝ) (2 / r) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold spectralWeight
  constructor
  · apply div_nonneg _ hr'.le
    linarith [Real.neg_one_le_cos (2 * Real.pi * (j.val : ℝ) / (r : ℝ) + θ)]
  · apply div_le_div_of_nonneg_right _ hr'.le
    linarith [Real.cos_le_one (2 * Real.pi * (j.val : ℝ) / (r : ℝ) + θ)]

lemma w_sum (r : ℕ) (hr : 2 ≤ r) (θ : ℝ) : ∑ j, spectralWeight r θ j = 1 := by
  have hr0 : 0 < r := by omega
  have h := sum_exp r hr0 1 θ
  have hnd : ¬ (r : ℤ) ∣ 1 := by
    intro hd
    have := Int.le_of_dvd one_pos hd
    omega
  rw [if_neg hnd] at h
  have hre := congrArg Complex.re h
  rw [Complex.re_sum] at hre
  simp only [Int.cast_one, one_mul, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hre
  have hr' : (r : ℝ) ≠ 0 := by positivity
  unfold spectralWeight
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have : ∑ j : Fin r, Real.cos (2 * Real.pi * (j.val : ℝ) / (r : ℝ) + θ) = 0 := by
    simpa [phi] using hre
  rw [this]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, add_zero]
  exact div_self hr'

lemma w_deriv_sum (r : ℕ) (hr : 0 < r) (θ : ℝ) :
    ∑ j, |deriv (fun u => spectralWeight r u j) θ| ≤ 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have : ∀ j : Fin r, |deriv (fun u => spectralWeight r u j) θ| ≤ 1 / (r : ℝ) := by
    intro j
    rw [(w_hasDeriv r hr j θ).deriv, abs_div, abs_neg, abs_of_pos hr']
    apply div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hr'.le
  calc ∑ j, |deriv (fun u => spectralWeight r u j) θ| ≤ ∑ j : Fin r, 1 / (r : ℝ) :=
        Finset.sum_le_sum fun j _ => this j
    _ = 1 := by simp; field_simp

lemma moment_deriv (r : ℕ) (hr : 0 < r) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (θ : ℝ) :
    |deriv (spectralMoment r ℓ) θ| / ℓ ≤ (2 / (r : ℝ)) ^ (ℓ - 1) := by
  have hd : HasDerivAt (spectralMoment r ℓ)
      (∑ j : Fin r, (ℓ : ℝ) * spectralWeight r θ j ^ (ℓ - 1) * (-(Real.sin (phi r θ j)) / r)) θ := by
    unfold spectralMoment
    apply HasDerivAt.fun_sum
    intro j _
    exact (w_hasDeriv r hr j θ).pow ℓ
  rw [hd.deriv]
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [div_le_iff₀ hℓ']
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  calc |∑ j : Fin r, (ℓ : ℝ) * spectralWeight r θ j ^ (ℓ - 1) * (-(Real.sin (phi r θ j)) / r)|
      ≤ ∑ j : Fin r, |(ℓ : ℝ) * spectralWeight r θ j ^ (ℓ - 1) * (-(Real.sin (phi r θ j)) / r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin r, (ℓ : ℝ) * (2 / (r : ℝ)) ^ (ℓ - 1) * |deriv (fun u => spectralWeight r u j) θ| := by
        apply Finset.sum_le_sum
        intro j _
        rw [(w_hasDeriv r hr j θ).deriv, abs_mul, abs_mul, abs_of_pos hℓ']
        have hw := w_mem r hr θ j
        have : |spectralWeight r θ j ^ (ℓ - 1)| ≤ (2 / (r : ℝ)) ^ (ℓ - 1) := by
          rw [abs_of_nonneg (pow_nonneg hw.1 _)]
          exact pow_le_pow_left₀ hw.1 hw.2 _
        have h3 := mul_le_mul_of_nonneg_left this hℓ'.le
        exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    _ = (ℓ : ℝ) * (2 / (r : ℝ)) ^ (ℓ - 1) * ∑ j : Fin r, |deriv (fun u => spectralWeight r u j) θ| := by
        rw [Finset.mul_sum]
    _ ≤ (ℓ : ℝ) * (2 / (r : ℝ)) ^ (ℓ - 1) * 1 := by
        apply mul_le_mul_of_nonneg_left (w_deriv_sum r hr θ)
        positivity
    _ = (2 / (r : ℝ)) ^ (ℓ - 1) * ℓ := by ring

end SCM.Dev.Path
end

section
open SingleCopyMoments.Adaptive

namespace SCM

theorem chk_spectral_path (r t : ℕ) (hr : 2 ≤ r) (hrt : r ≤ t) (htr : t ≤ 2*r-2) :
    (∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / r),
      (∀ j, spectralWeight r θ j ∈ Set.Icc 0 (2/(r : ℝ))) ∧
      (∑ j, spectralWeight r θ j) = 1 ∧
      (∑ j, |deriv (fun u => spectralWeight r u j) θ|) ≤ 1 ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → |deriv (spectralMoment r ℓ) θ| / (ℓ : ℝ) ≤
        (2/(r : ℝ))^(ℓ-1)) ∧
    (∀ k : ℕ, 1 ≤ k → k < r → ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / r),
      spectralMoment r k θ = spectralMoment r k 0) ∧
    spectralMoment r t 0 - spectralMoment r t (Real.pi/r) = spectralGap r t ∧
    0 < spectralGap r t := by
  have hr0 : 0 < r := by omega
  refine ⟨fun θ _ => ⟨SCM.Dev.Path.w_mem r hr0 θ, SCM.Dev.Path.w_sum r hr θ,
    SCM.Dev.Path.w_deriv_sum r hr0 θ, fun ℓ hℓ => SCM.Dev.Path.moment_deriv r hr0 ℓ hℓ θ⟩,
    fun k _ hk θ _ => SCM.Dev.Path.moment_const r k hr0 hk θ,
    SCM.Dev.Path.gap_eq r t hr hrt htr, SCM.Dev.Path.gap_pos r t hr hrt⟩

end SCM
end

theorem solution : type_of% @SCM.chk_spectral_path := @SCM.chk_spectral_path
