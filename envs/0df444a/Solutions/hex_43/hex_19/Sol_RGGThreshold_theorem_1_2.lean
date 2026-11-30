-- Prove2me | solution 1 for RGGThreshold.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:44:13.334879+00:00
-- url     : https://prove2.me/submissions/7d0f4205-e879-48e0-85d6-489dd055b17f

import Mathlib
import Theorems.hex_66.hex_e0.Thm_RGGThreshold_rb_tv_assembly
import Theorems.hex_7a.hex_9c.Thm_RGGThreshold_rb_er_mass
import Theorems.hex_e1.hex_ba.Thm_RGGThreshold_rb_rgg_mass
import Theorems.hex_38.hex_dc.Thm_RGGThreshold_rb_tLaw_basicn
import Theorems.hex_a6.hex_7c.Thm_RGGThreshold_rb_rep
import Theorems.hex_30.hex_b2.Thm_RGGThreshold_rb_cap
import Theorems.hex_0e.hex_56.Thm_RGGThreshold_rb_main_estn
import Theorems.hex_2c.hex_44.Thm_RGGThreshold_rb_E_typ
import Theorems.hex_89.hex_d6.Thm_RGGThreshold_rb_F_typn
import Theorems.hex_7b.hex_6d.Thm_RGGThreshold_rb_er_expmom
import Theorems.hex_2b.hex_42.Thm_RGGThreshold_rb_er_secmom
import Theorems.hex_c8.hex_a7.Thm_RGGThreshold_rb_kappa
import Theorems.hex_6b.hex_a4.Thm_RGGThreshold_rb_asymp

open MeasureTheory

namespace RBMAux
open RGGThreshold

open Classical in
theorem tv_step (n d : ℕ) (p τ K δ V M ηE ηF : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd1 : 1 ≤ d)
    (hnd : n ≤ d)
    (hT1 : ∀ H : SimpleGraph (Fin n), InEw K n p H →
      (tLaw n d).real {t | tGraph τ t = H ∧ t ∈ eventFn n d} ≤
        RGGDetect.erWeight p H * Real.exp (fH d p H + δ))
    (hF : (tLaw n d).real (eventFn n d)ᶜ ≤ ηF)
    (hE : (RGGDetect.prior n d).real {x | ¬ InEw K n p (RGGDetect.rggGraph τ x)} ≤ ηE)
    (hV : ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * fH d p H ^ 2 ≤ V)
    (hM1 : ∑ H : SimpleGraph (Fin n),
      (if InEw K n p H then RGGDetect.erWeight p H * Real.exp (2 * fH d p H) else 0) ≤ M)
    (hM2 : ∑ H : SimpleGraph (Fin n),
      (if InEw K n p H then RGGDetect.erWeight p H * Real.exp (-(2 * fH d p H)) else 0) ≤ M)
    (hδ : 0 ≤ δ) :
    IsingLTL.BeliefProp.tvDist (fun H : SimpleGraph (Fin n) => (RGGDetect.erLaw n p).real {H})
      (fun H : SimpleGraph (Fin n) => (RGGDetect.rggLaw n d τ).real {H}) ≤
      Real.exp δ * Real.sqrt V * Real.sqrt (2 * M) + (Real.exp δ - 1) + ηE + ηF := by
  obtain ⟨hw0, hwμ, hw1⟩ := rb_er_mass n p hp0 hp1
  obtain ⟨_, hν1, hνS⟩ := rb_rgg_mass n d τ hd1
  obtain ⟨hprob, hmeasG, hmeasF⟩ := rb_tLaw_basicn n d hnd τ
  have hμeq : (fun H : SimpleGraph (Fin n) => (RGGDetect.erLaw n p).real {H}) =
      fun H => RGGDetect.erWeight p H := funext hwμ
  rw [hμeq]
  refine rb_tv_assembly (fun H => RGGDetect.erWeight p H)
    (fun H : SimpleGraph (Fin n) => (RGGDetect.rggLaw n d τ).real {H})
    (fun H => (tLaw n d).real {t | tGraph τ t = H ∧ t ∈ eventFn n d})
    (fun H => (tLaw n d).real {t | tGraph τ t = H ∧ t ∉ eventFn n d})
    (fun H => fH d p H) (fun H => InEw K n p H) δ V M ηE ηF
    hw0 (fun _ => measureReal_nonneg) hw1 hν1 (fun _ => measureReal_nonneg)
    (fun _ => measureReal_nonneg) ?_ ?_ hT1 ?_ hV hM1 hM2 hδ
  · intro H
    rw [rb_rep n d hnd τ H]
    have h := measureReal_inter_add_sdiff (μ := tLaw n d)
      (s := {t | tGraph τ t = H}) hmeasF
    rw [← h]
    rfl
  · have hU : (⋃ H ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
        {t | tGraph τ t = H ∧ t ∉ eventFn n d}) = (eventFn n d)ᶜ := by
      ext t; simp
    have := measureReal_biUnion_finset (μ := tLaw n d) (s := Finset.univ)
      (f := fun H => {t | tGraph τ t = H ∧ t ∉ eventFn n d}) ?_ ?_
    · rw [hU] at this
      rw [← this]; exact hF
    · intro H _ H' _ hne
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro t ⟨h1, _⟩ ⟨h2, _⟩
      exact hne (h1.symm.trans h2)
    · intro H _
      exact (hmeasG H).inter hmeasF.compl
  · have h := hνS {H | ¬ InEw K n p H}
    have h2 : ∑ x, (if InEw K n p x then 0 else (RGGDetect.rggLaw n d τ).real {x}) =
        (RGGDetect.prior n d).real {x | ¬ InEw K n p (RGGDetect.rggGraph τ x)} := by
      rw [← show {x | RGGDetect.rggGraph τ x ∈ {H | ¬InEw K n p H}} =
        {x | ¬ InEw K n p (RGGDetect.rggGraph τ x)} from rfl, ← h]
      refine Finset.sum_congr rfl fun H _ => ?_
      by_cases hH : InEw K n p H
      · rw [if_pos hH, if_neg (by simpa using hH)]
      · rw [if_neg hH, if_pos (by simpa using hH)]
    rw [h2]; exact hE



theorem rp32 (L : ℝ) (hL : 0 ≤ L) : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]; norm_num

theorem rp52 (L : ℝ) (hL : 0 ≤ L) : (L ^ (5 / 2 : ℝ)) ^ 2 = L ^ 5 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]; norm_num

theorem rp52le (L : ℝ) (hL : 1 ≤ L) : L ^ (5 / 2 : ℝ) ≤ L ^ 3 := by
  have : L ^ (5 / 2 : ℝ) ≤ L ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  simpa using this

theorem sq_le_of_abs {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have := pow_le_pow_left₀ (abs_nonneg a) h 2
  simpa [sq_abs] using this

theorem num_bounds (X L p C Cκ c0 d κ1 κ2 κ3 : ℝ) (hX : 1 ≤ X) (hL : 1 ≤ L) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hC : 1 ≤ C) (hc0 : 0 < c0) (hd : C * X ^ 3 * L ^ 3 ≤ d)
    (hκ1 : |κ1| ≤ Cκ * L ^ (3 / 2 : ℝ)) (hκ2 : |κ2| ≤ Cκ * L ^ 2)
    (hκ3 : |κ3| ≤ Cκ * L ^ (5 / 2 : ℝ)) (hC1 : (2 * Cκ / c0) ^ 2 ≤ C) (hC2 : 2 * Cκ / c0 ≤ C) :
    κ1 ^ 2 / d * X ^ 3 ≤ Cκ ^ 2 / C ∧ κ2 ^ 2 / d ^ 2 * X ^ 4 ≤ Cκ ^ 2 / C ∧
    κ3 ^ 2 / d ^ 2 * (X ^ 4 * p) ≤ Cκ ^ 2 / C ∧
    |2 * κ1 / Real.sqrt d| ≤ c0 / X ^ (3 / 2 : ℝ) ∧ |2 * κ2 / d| ≤ c0 / X ^ 3 ∧
    |2 * κ3 / d| ≤ c0 / X ^ 3 := by
  have hL0 : 0 ≤ L := by linarith
  have hX0 : 0 < X := by linarith
  have hCp : 0 < C := by linarith
  have hCκ : 0 ≤ Cκ := by
    have h := le_trans (abs_nonneg _) hκ2
    have h2 : (0:ℝ) < L ^ 2 := by positivity
    nlinarith
  have hL3 : 0 < L ^ 3 := by positivity
  have hX3 : 0 < X ^ 3 := by positivity
  have hdp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have k1 : κ1 ^ 2 ≤ Cκ ^ 2 * L ^ 3 := by
    have := sq_le_of_abs hκ1; rw [mul_pow, rp32 L hL0] at this; exact this
  have k2 : κ2 ^ 2 ≤ Cκ ^ 2 * L ^ 4 := by
    have := sq_le_of_abs hκ2; rw [mul_pow] at this; nlinarith
  have k3 : κ3 ^ 2 ≤ Cκ ^ 2 * L ^ 5 := by
    have := sq_le_of_abs hκ3; rw [mul_pow, rp52 L hL0] at this; exact this
  have hd2 : C ^ 2 * X ^ 6 * L ^ 6 ≤ d ^ 2 := by
    have h0 : 0 ≤ C * X ^ 3 * L ^ 3 := by positivity
    have := pow_le_pow_left₀ h0 hd 2
    nlinarith
  have hX46 : X ^ 4 ≤ X ^ 6 := pow_le_pow_right₀ hX (by norm_num)
  have hL46 : L ^ 4 ≤ L ^ 6 := pow_le_pow_right₀ hL (by norm_num)
  have hL56 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL (by norm_num)
  have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
  have hCC : C ≤ C ^ 2 := by nlinarith
  have hcc1 : 4 * Cκ ^ 2 ≤ C * c0 ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)] at hC1; nlinarith
  have hcc2 : 2 * Cκ ≤ C * c0 := by rw [div_le_iff₀ hc0] at hC2; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hdp hCp]
    calc κ1 ^ 2 * X ^ 3 * C ≤ Cκ ^ 2 * L ^ 3 * X ^ 3 * C := by gcongr
      _ = Cκ ^ 2 * (C * X ^ 3 * L ^ 3) := by ring
      _ ≤ Cκ ^ 2 * d := by gcongr
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hCp]
    calc κ2 ^ 2 * X ^ 4 * C ≤ Cκ ^ 2 * L ^ 4 * X ^ 4 * C := by gcongr
      _ ≤ Cκ ^ 2 * L ^ 6 * X ^ 6 * C ^ 2 := by gcongr
      _ = Cκ ^ 2 * (C ^ 2 * X ^ 6 * L ^ 6) := by ring
      _ ≤ Cκ ^ 2 * d ^ 2 := by gcongr
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hCp]
    calc κ3 ^ 2 * (X ^ 4 * p) * C ≤ Cκ ^ 2 * L ^ 5 * (X ^ 4 * 1) * C := by gcongr
      _ ≤ Cκ ^ 2 * L ^ 6 * X ^ 6 * C ^ 2 := by
          rw [mul_one]; gcongr
      _ = Cκ ^ 2 * (C ^ 2 * X ^ 6 * L ^ 6) := by ring
      _ ≤ Cκ ^ 2 * d ^ 2 := by gcongr
  · apply abs_le_of_sq_le_sq _ (by positivity)
    rw [div_pow, div_pow, Real.sq_sqrt hdp.le, rp32 X hX0.le, div_le_div_iff₀ hdp hX3]
    calc (2 * κ1) ^ 2 * X ^ 3 ≤ 4 * (Cκ ^ 2 * L ^ 3) * X ^ 3 := by nlinarith
      _ = (4 * Cκ ^ 2) * (L ^ 3 * X ^ 3) := by ring
      _ ≤ (C * c0 ^ 2) * (L ^ 3 * X ^ 3) := by gcongr
      _ = c0 ^ 2 * (C * X ^ 3 * L ^ 3) := by ring
      _ ≤ c0 ^ 2 * d := by gcongr
  · rw [abs_div, abs_mul, abs_of_pos hdp, div_le_div_iff₀ hdp hX3]
    calc |(2:ℝ)| * |κ2| * X ^ 3 ≤ 2 * (Cκ * L ^ 2) * X ^ 3 := by
          rw [abs_two]; gcongr
      _ = (2 * Cκ) * (L ^ 2 * X ^ 3) := by ring
      _ ≤ (C * c0) * (L ^ 3 * X ^ 3) := by gcongr
      _ = c0 * (C * X ^ 3 * L ^ 3) := by ring
      _ ≤ c0 * d := by gcongr
  · rw [abs_div, abs_mul, abs_of_pos hdp, div_le_div_iff₀ hdp hX3]
    calc |(2:ℝ)| * |κ3| * X ^ 3 ≤ 2 * (Cκ * L ^ (5 / 2 : ℝ)) * X ^ 3 := by
          rw [abs_two]; gcongr
      _ = (2 * Cκ) * (L ^ (5 / 2 : ℝ) * X ^ 3) := by ring
      _ ≤ (C * c0) * (L ^ 3 * X ^ 3) := by gcongr; exact rp52le L hL
      _ = c0 * (C * X ^ 3 * L ^ 3) := by ring
      _ ≤ c0 * d := by gcongr




theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

theorem large_n (n : ℕ) (hn : 3 ≤ n) (p : ℝ) (B1 : ℕ) (hp0 : 0 < p) (hp13 : p ≤ 1 / 3)
    (hpA : (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ (B1 + 1) ≤ p) (C1 : ℝ)
    (hC1n : C1 ≤ (n : ℝ) ^ (3 / 5 : ℝ)) (C : ℝ) (hC : 1 ≤ C) (d : ℕ)
    (hd : C * (n : ℝ) ^ 3 * p ^ 3 * Real.log (1 / p) ^ 3 ≤ d) :
    1 ≤ Real.log n ∧ (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ p ∧ 1 ≤ (n : ℝ) * p ∧ 1 ≤ Real.log (1 / p) ∧
    ((n : ℝ) * p) ^ 3 ≤ d ∧ (n : ℝ) ^ (12 / 5 : ℝ) ≤ d ∧ (n : ℝ) ≤ d ∧
    (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B1 ≤ p ∧
    C1 * (n : ℝ) ^ 2 * p * Real.log n ^ B1 ≤ d := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hlogn : 1 ≤ Real.log n :=
    (one_lt_log_three.le).trans (Real.log_le_log (by norm_num) hn3)
  have hL : 1 ≤ Real.log (1 / p) := by
    have : (3 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
    exact (one_lt_log_three.le).trans (Real.log_le_log (by norm_num) this)
  set y := (n : ℝ) ^ (-(1 / 5 : ℝ)) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hn0 _
  have hyk : ∀ k : ℕ, y ^ k = (n : ℝ) ^ (-(1 / 5 : ℝ) * k) := fun k => by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have hLA : 1 ≤ Real.log n ^ (B1 + 1) := one_le_pow₀ hlogn
  have hpy : y ≤ p := le_trans (le_mul_of_one_le_right hy0.le hLA) hpA
  -- n * y ≥ 1
  have hny : 1 ≤ (n : ℝ) * y := by
    have h5 : ((n : ℝ) * y) ^ 5 = (n : ℝ) ^ 4 := by
      rw [mul_pow, hyk 5]
      have : (n : ℝ) ^ (-(1 / 5 : ℝ) * (5 : ℕ)) = (n : ℝ)⁻¹ := by
        rw [show (-(1 / 5 : ℝ) * (5 : ℕ)) = -1 by norm_num, Real.rpow_neg_one]
      rw [this]; field_simp
    by_contra h
    push Not at h
    have : ((n : ℝ) * y) ^ 5 < 1 := pow_lt_one₀ (by positivity) h (by norm_num)
    rw [h5] at this
    have : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
    linarith
  have hX : 1 ≤ (n : ℝ) * p := le_trans hny (by gcongr)
  have hX3d : ((n : ℝ) * p) ^ 3 ≤ d := by
    have hL3 : 1 ≤ Real.log (1 / p) ^ 3 := one_le_pow₀ hL
    have hX3 : 0 ≤ ((n : ℝ) * p) ^ 3 := by positivity
    calc ((n : ℝ) * p) ^ 3 = 1 * ((n : ℝ) * p) ^ 3 * 1 := by ring
      _ ≤ C * ((n : ℝ) * p) ^ 3 * Real.log (1 / p) ^ 3 := by gcongr
      _ = C * (n : ℝ) ^ 3 * p ^ 3 * Real.log (1 / p) ^ 3 := by ring
      _ ≤ d := hd
  have h125 : (n : ℝ) ^ (12 / 5 : ℝ) ≤ ((n : ℝ) * p) ^ 3 := by
    have : (n : ℝ) ^ (12 / 5 : ℝ) = (n : ℝ) ^ 3 * y ^ 3 := by
      rw [hyk 3, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn0]; norm_num
    rw [this, mul_pow]; gcongr
  have hnd : (n : ℝ) ≤ d := by
    have : (n : ℝ) ≤ (n : ℝ) ^ (12 / 5 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 12 / 5 by norm_num)
      simpa using this
    linarith
  have hLB : Real.log n ^ B1 ≤ Real.log n ^ (B1 + 1) := pow_le_pow_right₀ hlogn (by omega)
  have hpB : y * Real.log n ^ B1 ≤ p := le_trans (by gcongr) hpA
  refine ⟨hlogn, hpy, hX, hL, hX3d, h125.trans hX3d, hnd, hpB, ?_⟩
  -- C1 n² p log^B1 ≤ n² p (n p²) = (np)^3 ≤ d
  have hny2 : (n : ℝ) * y ^ 2 = (n : ℝ) ^ (3 / 5 : ℝ) := by
    rw [hyk 2]
    have : (n : ℝ) ^ (3 / 5 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ) * ((2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hn0]; norm_num
    rw [this, Real.rpow_one]
  have hlogB0 : 0 ≤ Real.log n ^ B1 := by positivity
  have key : C1 * Real.log n ^ B1 ≤ (n : ℝ) * p ^ 2 := by
    have h1 : (n : ℝ) * (y * Real.log n ^ (B1 + 1)) ^ 2 ≤ (n : ℝ) * p ^ 2 := by
      have h0 : 0 ≤ y * Real.log n ^ (B1 + 1) := by positivity
      gcongr
    have h2 : Real.log n ^ B1 ≤ (Real.log n ^ (B1 + 1)) ^ 2 := by
      calc Real.log n ^ B1 ≤ Real.log n ^ (B1 + 1) := hLB
        _ ≤ (Real.log n ^ (B1 + 1)) ^ 2 := by nlinarith
    calc C1 * Real.log n ^ B1 ≤ (n : ℝ) ^ (3 / 5 : ℝ) * Real.log n ^ B1 := by gcongr
      _ ≤ (n : ℝ) ^ (3 / 5 : ℝ) * (Real.log n ^ (B1 + 1)) ^ 2 := by
          gcongr
      _ = (n : ℝ) * (y * Real.log n ^ (B1 + 1)) ^ 2 := by rw [← hny2]; ring
      _ ≤ (n : ℝ) * p ^ 2 := h1
  calc C1 * (n : ℝ) ^ 2 * p * Real.log n ^ B1 = ((n : ℝ) ^ 2 * p) * (C1 * Real.log n ^ B1) := by
        ring
    _ ≤ ((n : ℝ) ^ 2 * p) * ((n : ℝ) * p ^ 2) := by gcongr
    _ = ((n : ℝ) * p) ^ 3 := by ring
    _ ≤ d := hX3d



theorem fH_sq {n : ℕ} (d : ℕ) (p : ℝ) (H : SimpleGraph (Fin n)) :
    fH d p H ^ 2 ≤ 3 * (kappaTri p ^ 2 / d * signedTri p H Finset.univ ^ 2 +
      kappaC4 p ^ 2 / d ^ 2 * signedC4 p H Finset.univ ^ 2 +
      kappaDia p ^ 2 / d ^ 2 * signedDia p H Finset.univ ^ 2) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have e1 : (kappaTri p * signedTri p H Finset.univ / Real.sqrt d) ^ 2 =
      kappaTri p ^ 2 / d * signedTri p H Finset.univ ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hd]; ring
  have e2 : (kappaC4 p * signedC4 p H Finset.univ / d) ^ 2 =
      kappaC4 p ^ 2 / d ^ 2 * signedC4 p H Finset.univ ^ 2 := by ring
  have e3 : (kappaDia p * signedDia p H Finset.univ / d) ^ 2 =
      kappaDia p ^ 2 / d ^ 2 * signedDia p H Finset.univ ^ 2 := by ring
  have key : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  unfold fH
  rw [← e1, ← e2, ← e3]
  exact key _ _ _

theorem fH_two {n : ℕ} (d : ℕ) (p : ℝ) (H : SimpleGraph (Fin n)) :
    2 * fH d p H = (2 * kappaTri p / Real.sqrt d) * signedTri p H Finset.univ +
      (2 * kappaC4 p / d) * signedC4 p H Finset.univ +
      (2 * kappaDia p / d) * signedDia p H Finset.univ := by
  unfold fH; ring

theorem fH_negtwo {n : ℕ} (d : ℕ) (p : ℝ) (H : SimpleGraph (Fin n)) :
    -(2 * fH d p H) = (-(2 * kappaTri p / Real.sqrt d)) * signedTri p H Finset.univ +
      (-(2 * kappaC4 p / d)) * signedC4 p H Finset.univ +
      (-(2 * kappaDia p / d)) * signedDia p H Finset.univ := by
  unfold fH; ring

end RBMAux

open RGGThreshold RBMAux in
theorem solution :
    ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : ℝ, 0 < p → p ≤ 1 / 3 → (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ A ≤ p →
    ∀ d : ℕ, C * (n : ℝ) ^ 3 * p ^ 3 * Real.log (1 / p) ^ 3 ≤ d →
    ∀ τ : ℝ, RGGDetect.capProb d τ = p →
    IsingLTL.BeliefProp.tvDist (fun H : SimpleGraph (Fin n) => (RGGDetect.erLaw n p).real {H})
      (fun H : SimpleGraph (Fin n) => (RGGDetect.rggLaw n d τ).real {H}) ≤ ε := by
  classical
  obtain ⟨K, hK, hEt⟩ := rb_E_typ
  obtain ⟨C1, B1, N1, hC1, hT1⟩ := rb_main_estn K hK
  obtain ⟨c0, M, hc0, N4, hT4⟩ := rb_er_expmom K hK
  obtain ⟨Cκ, hCκ, hκ⟩ := rb_kappa
  refine ⟨B1 + 1, fun ε hε => ?_⟩
  set M' : ℝ := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  have hMM' : M ≤ M' := le_max_left _ _
  have hsq0 : 0 < Real.sqrt (2 * M') := Real.sqrt_pos.mpr (by linarith)
  set Vs : ℝ := (ε / (4 * Real.exp 1 * Real.sqrt (2 * M'))) ^ 2 with hVs
  have hVs0 : 0 < Vs := by
    have : 0 < ε / (4 * Real.exp 1 * Real.sqrt (2 * M')) := by positivity
    positivity
  set C : ℝ := max (max 1 ((2 * Cκ / c0) ^ 2)) (max (2 * Cκ / c0) (9 * Cκ ^ 2 / Vs)) with hCdef
  have hC1' : 1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCa : (2 * Cκ / c0) ^ 2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCb : 2 * Cκ / c0 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCc : 9 * Cκ ^ 2 / Vs ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨N2, hN2⟩ := hEt (ε / 4) (by positivity)
  obtain ⟨N3, hN3⟩ := rb_F_typn (ε / 4) (by positivity)
  set δ0 : ℝ := min 1 (Real.log (1 + ε / 4)) with hδ0
  have hδ00 : 0 < δ0 := lt_min one_pos (Real.log_pos (by linarith))
  obtain ⟨N5, hN5⟩ := rb_asymp C1 B1 δ0 hδ00
  obtain ⟨N6, hN6⟩ : ∃ N6 : ℕ, ∀ n : ℕ, N6 ≤ n → C1 ≤ (n : ℝ) ^ (3 / 5 : ℝ) := by
    have h := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3 / 5)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop C1)
    exact Filter.eventually_atTop.mp h
  refine ⟨C, by linarith, max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) 3), ?_⟩
  intro n hn p hp0 hp13 hpA d hd τ hτ
  simp only [max_le_iff] at hn
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7⟩ := hn
  obtain ⟨hlogn, hpy, hX, hL, hX3d, h125, hnd, hpB, hT1d⟩ :=
    large_n n h7 p B1 hp0 hp13 hpA C1 (hN6 n h6) C hC1' d hd
  have hnd' : n ≤ d := by exact_mod_cast hnd
  have hd2 : 2 ≤ d := by omega
  have hp1 : p ≤ 1 := by linarith
  have hτ' : (sphMarg d).real (Set.Ici τ) = p := by rw [← rb_cap d hd2 τ]; exact hτ
  have hX3d' : (n : ℝ) ^ 3 * p ^ 3 ≤ d := by rw [← mul_pow]; exact hX3d
  have hδle : C1 * Real.log n ^ B1 * n * Rerr n d p ≤ δ0 := hN5 n h5 p hpA hp1 d hX3d'
  have hδ0' : 0 ≤ C1 * Real.log n ^ B1 * n * Rerr n d p := by
    have : 0 ≤ Real.log n := by linarith
    unfold Rerr; positivity
  obtain ⟨k1, k2, k3⟩ := hκ p hp0 hp13
  have hdX : C * ((n : ℝ) * p) ^ 3 * Real.log (1 / p) ^ 3 ≤ (d : ℝ) := by
    calc C * ((n : ℝ) * p) ^ 3 * Real.log (1 / p) ^ 3
        = C * (n : ℝ) ^ 3 * p ^ 3 * Real.log (1 / p) ^ 3 := by ring
      _ ≤ (d : ℝ) := hd
  obtain ⟨nb1, nb2, nb3, t1, t2, t3⟩ := num_bounds ((n : ℝ) * p) (Real.log (1 / p)) p C Cκ c0 d
    (kappaTri p) (kappaC4 p) (kappaDia p) hX hL hp0 hp1 hC1' hc0 hdX k1 k2 k3 hCa hCb
  obtain ⟨s1, s2, s3⟩ := rb_er_secmom n p hp0.le hp1
  obtain ⟨hw0, _, _⟩ := rb_er_mass n p hp0.le hp1
  -- second moment
  have hV : ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * fH d p H ^ 2 ≤ 9 * Cκ ^ 2 / C := by
    calc ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * fH d p H ^ 2
        ≤ ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H *
          (3 * (kappaTri p ^ 2 / d * signedTri p H Finset.univ ^ 2 +
            kappaC4 p ^ 2 / d ^ 2 * signedC4 p H Finset.univ ^ 2 +
            kappaDia p ^ 2 / d ^ 2 * signedDia p H Finset.univ ^ 2)) :=
          Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (fH_sq d p H) (hw0 H)
      _ = 3 * (kappaTri p ^ 2 / d *
            ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * signedTri p H Finset.univ ^ 2 +
          kappaC4 p ^ 2 / d ^ 2 *
            ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * signedC4 p H Finset.univ ^ 2 +
          kappaDia p ^ 2 / d ^ 2 *
            ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * signedDia p H Finset.univ ^ 2) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun H _ => ?_
          ring
      _ ≤ 3 * (kappaTri p ^ 2 / d * ((n : ℝ) * p) ^ 3 + kappaC4 p ^ 2 / d ^ 2 * ((n : ℝ) * p) ^ 4 +
          kappaDia p ^ 2 / d ^ 2 * (((n : ℝ) * p) ^ 4 * p)) := by
          have a1 : 0 ≤ kappaTri p ^ 2 / d := by positivity
          have a2 : 0 ≤ kappaC4 p ^ 2 / d ^ 2 := by positivity
          have a3 : 0 ≤ kappaDia p ^ 2 / d ^ 2 := by positivity
          have b1 : ((n : ℝ) * p) ^ 3 = (n : ℝ) ^ 3 * p ^ 3 := by ring
          have b2 : ((n : ℝ) * p) ^ 4 = (n : ℝ) ^ 4 * p ^ 4 := by ring
          have b3 : ((n : ℝ) * p) ^ 4 * p = (n : ℝ) ^ 4 * p ^ 5 := by ring
          rw [b1, b3, b2]
          gcongr
      _ ≤ 3 * (Cκ ^ 2 / C + Cκ ^ 2 / C + Cκ ^ 2 / C) := by gcongr
      _ = 9 * Cκ ^ 2 / C := by ring
  have hM1 : ∑ H : SimpleGraph (Fin n),
      (if InEw K n p H then RGGDetect.erWeight p H * Real.exp (2 * fH d p H) else 0) ≤ M' := by
    have := hT4 n h4 p hpy hp13 _ _ _ t1 t2 t3
    refine le_trans (le_of_eq ?_) (this.trans hMM')
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [fH_two]
  have hM2 : ∑ H : SimpleGraph (Fin n),
      (if InEw K n p H then RGGDetect.erWeight p H * Real.exp (-(2 * fH d p H)) else 0) ≤ M' := by
    have := hT4 n h4 p hpy hp13 (-(2 * kappaTri p / Real.sqrt d)) (-(2 * kappaC4 p / d))
      (-(2 * kappaDia p / d)) (by rw [abs_neg]; exact t1) (by rw [abs_neg]; exact t2)
      (by rw [abs_neg]; exact t3)
    refine le_trans (le_of_eq ?_) (this.trans hMM')
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [fH_negtwo]
  have key := tv_step n d p τ K (C1 * Real.log n ^ B1 * n * Rerr n d p) (9 * Cκ ^ 2 / C) M'
    (ε / 4) (ε / 4) hp0.le hp1 (by omega) hnd'
    (fun H hH => hT1 n h1 p hpB hp13 d hT1d h125 hX3d' τ hτ' H hH) (hN3 n h3 d h125)
    (hN2 n h2 p hpy hp13 d h125 τ hτ) hV hM1 hM2 hδ0'
  refine key.trans ?_
  set δ := C1 * Real.log n ^ B1 * n * Rerr n d p
  have hδ1 : δ ≤ 1 := hδle.trans (min_le_left _ _)
  have hδ2 : Real.exp δ ≤ 1 + ε / 4 := by
    calc Real.exp δ ≤ Real.exp (Real.log (1 + ε / 4)) :=
          Real.exp_le_exp.mpr (hδle.trans (min_le_right _ _))
      _ = 1 + ε / 4 := Real.exp_log (by linarith)
  have hδ3 : Real.exp δ ≤ Real.exp 1 := Real.exp_le_exp.mpr hδ1
  have hVle : 9 * Cκ ^ 2 / C ≤ Vs := by
    rw [div_le_iff₀ hVs0] at hCc
    rw [div_le_iff₀ (by linarith)]; linarith
  have hsqV : Real.sqrt (9 * Cκ ^ 2 / C) ≤ ε / (4 * Real.exp 1 * Real.sqrt (2 * M')) := by
    calc Real.sqrt (9 * Cκ ^ 2 / C) ≤ Real.sqrt Vs := Real.sqrt_le_sqrt hVle
      _ = ε / (4 * Real.exp 1 * Real.sqrt (2 * M')) := by
          rw [hVs, Real.sqrt_sq (by positivity)]
  have hfirst : Real.exp δ * Real.sqrt (9 * Cκ ^ 2 / C) * Real.sqrt (2 * M') ≤ ε / 4 := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    calc Real.exp δ * Real.sqrt (9 * Cκ ^ 2 / C) * Real.sqrt (2 * M')
        ≤ Real.exp 1 * (ε / (4 * Real.exp 1 * Real.sqrt (2 * M'))) * Real.sqrt (2 * M') := by
          gcongr
      _ = ε / 4 := by field_simp
  linarith
