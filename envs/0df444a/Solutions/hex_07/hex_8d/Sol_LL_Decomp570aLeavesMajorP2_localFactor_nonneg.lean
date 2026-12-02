-- Prove2me | solution 1 for LL_Decomp570aLeavesMajorP2.localFactor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-02T03:03:59.158254+00:00
-- url     : https://prove2.me/submissions/0dc0c15f-a446-4289-99a6-9ed4cb76cb07

import Mathlib
import Definitions.hex_5e.hex_bc.Def_LL_Decomp570aLeavesMajorP2_e
import Definitions.hex_9e.hex_24.Def_LL_Decomp570aLeavesMajorP2_residueSum
import Definitions.hex_cb.hex_f6.Def_LL_Decomp570aLeavesMajorP2_singularCoefficient
namespace LL_Decomp570aLeavesMajorP2

theorem lf_norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem lf_filter (p : ℕ) (hp : p.Prime) :
    (Finset.Icc 1 p).filter (fun m => Nat.Coprime m p) = Finset.Ico 1 p := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hc⟩
    refine ⟨h1, lt_of_le_of_ne h2 ?_⟩
    rintro rfl
    rw [Nat.coprime_self] at hc
    exact hp.one_lt.ne' hc
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, h2.le⟩, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_)⟩
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega

theorem lf_ram (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : a ∈ Finset.Ico 1 p) :
    residueSum p a 1 = -1 := by
  rw [Finset.mem_Ico] at ha
  unfold residueSum
  rw [lf_filter p hp]
  set ζ : ℂ := e ((a : ℝ) / p) with hζ
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hterm : ∀ m : ℕ, e ((a : ℝ) * (m : ℝ) ^ 1 / p) = ζ ^ m := by
    intro m
    rw [hζ]; unfold e
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  simp only [hterm]
  have hζp : ζ ^ p = 1 := by
    rw [hζ]; unfold e
    rw [← Complex.exp_nat_mul]
    have : ((p : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((a : ℝ) / p : ℝ) : ℂ))
        = ((a : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      push_cast
      field_simp
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  have hζ1 : ζ ≠ 1 := by
    rw [hζ]; unfold e
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h3 : ((((a : ℝ) / p : ℝ)) : ℂ) = ((n : ℝ) : ℂ) := by
      apply mul_left_cancel₀ h2
      rw [hn]; push_cast; ring
    have h4 : (a : ℝ) / p = n := by exact_mod_cast h3
    have h5 : (0 : ℝ) < n := by
      rw [← h4]; apply div_pos _ hpos; exact_mod_cast (show 0 < a by omega)
    have h6 : (n : ℝ) < 1 := by
      rw [← h4, div_lt_one hpos]; exact_mod_cast ha.2
    have h7 : (0 : ℤ) < n := by exact_mod_cast h5
    have h8 : n < (1 : ℤ) := by exact_mod_cast h6
    omega
  rw [Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ p), geom_sum_eq hζ1, hζp]
  simp

theorem lf_S (p : ℕ) (hp : p.Prime) (a : ℕ) :
    ‖residueSum p a 2‖ ≤ (p : ℝ) - 1 := by
  unfold residueSum
  rw [lf_filter p hp]
  calc ‖∑ m ∈ Finset.Ico 1 p, e ((a : ℝ) * (m : ℝ) ^ 2 / p)‖
      ≤ ∑ m ∈ Finset.Ico 1 p, ‖e ((a : ℝ) * (m : ℝ) ^ 2 / p)‖ := norm_sum_le _ _
    _ = (p : ℝ) - 1 := by
      simp only [lf_norm_e, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hp.one_le]; simp

theorem localFactor_nonneg (r : ℤ) (p : Nat.Primes) :
    0 ≤ 1 + (singularCoefficient r (p : ℕ)).re := by
  obtain ⟨p, hp⟩ := p
  show 0 ≤ 1 + (singularCoefficient r p).re
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have htot : (Nat.totient p : ℂ) = (((p : ℝ) - 1 : ℝ) : ℂ) := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le]; push_cast; ring
  unfold singularCoefficient
  rw [lf_filter p hp, htot]
  set N := ∑ a ∈ Finset.Ico 1 p, residueSum p a 1 * residueSum p a 2 ^ 2 * e (-(a : ℝ) * r / p)
    with hNdef
  have hN : ‖N‖ ≤ ((p : ℝ) - 1) ^ 3 := by
    calc ‖N‖ ≤ ∑ a ∈ Finset.Ico 1 p,
          ‖residueSum p a 1 * residueSum p a 2 ^ 2 * e (-(a : ℝ) * r / p)‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.Ico 1 p, ((p : ℝ) - 1) ^ 2 := by
          apply Finset.sum_le_sum
          intro a ha
          rw [norm_mul, norm_mul, norm_pow, lf_norm_e, lf_ram p hp a ha]
          simp only [norm_neg, norm_one, one_mul, mul_one]
          have := lf_S p hp a
          have h0 : 0 ≤ ‖residueSum p a 2‖ := norm_nonneg _
          nlinarith
      _ = ((p : ℝ) - 1) ^ 3 := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          rw [Nat.cast_sub hp.one_le]; push_cast; ring
  have hq : ‖N / ((((p : ℝ) - 1 : ℝ) : ℂ)) ^ 3‖ ≤ 1 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [div_le_one (by positivity)]
    exact hN
  have := Complex.abs_re_le_norm (N / ((((p : ℝ) - 1 : ℝ) : ℂ)) ^ 3)
  have := neg_abs_le (N / ((((p : ℝ) - 1 : ℝ) : ℂ)) ^ 3).re
  linarith

end LL_Decomp570aLeavesMajorP2

theorem solution (r : ℤ) (p : Nat.Primes) :
    0 ≤ 1 + (LL_Decomp570aLeavesMajorP2.singularCoefficient r (p : ℕ)).re :=
  LL_Decomp570aLeavesMajorP2.localFactor_nonneg r p
