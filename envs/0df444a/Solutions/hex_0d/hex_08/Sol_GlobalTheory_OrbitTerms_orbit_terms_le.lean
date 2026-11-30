-- Prove2me | solution 1 for GlobalTheory.OrbitTerms.orbit_terms_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:26:02.614916+00:00
-- url     : https://prove2.me/submissions/b846e908-5fa5-4555-8716-190a38f4960f

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParameterInequalitiesGood
import Theorems.hex_e2.hex_cd.Thm_GlobalTheory_OrbitTerms_markedBound_bounds
import Theorems.hex_35.hex_cd.Thm_GlobalTheory_OrbitTerms_binUpper_le
import Theorems.hex_4c.hex_b4.Thm_GlobalTheory_OrbitTerms_exists_log_le_rpow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NT Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.OrbitTerms
namespace GlobalTheory.OrbitTerms
theorem _root_.solution : ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ Cb x₀ : ℝ, 0 < Cb ∧ ∀ s : Scale, s.eps = eps → x₀ ≤ s.x → ∀ n L₂ : ℕ, s.x ^ (eps / 4) ≤ (n : ℝ) → (n : ℝ) ≤ 2 * s.x ^ Formalism.MainNotions.G.hG s → (L₂ : ℝ) ≤ 1242 / eps → (Formalism.MainNotions.G.orbitSmallMultiplicity (Formalism.MainNotions.G.rG s) (Formalism.MainNotions.G.hG s) s.x + 1) * ((6 * Formalism.MainNotions.G.rG s + 1) * Formalism.MainNotions.G.goodU s.delta1) ≤ n ∧ (n : ℝ) * (L₂.choose (Formalism.MainNotions.G.KG s) : ℝ) * s.delta1 ^ Formalism.MainNotions.G.KG s + n * (1 - Formalism.G0.markedBound s.delta1 (Formalism.MainNotions.G.rG s) (Formalism.MainNotions.G.goodU s.delta1)) ^ Formalism.MainNotions.G.orbitSmallMultiplicity (Formalism.MainNotions.G.rG s) (Formalism.MainNotions.G.hG s) s.x + n * Formalism.G0.binUpper (Formalism.MainNotions.G.goodG' (Formalism.MainNotions.G.rG s) s.delta1 (Formalism.MainNotions.G.hG s) s.x) s.delta1 (Formalism.MainNotions.G.orbitWindowCount (Formalism.MainNotions.G.rG s) s.delta1 (Formalism.MainNotions.G.hG s) s.x - 1) ≤ Cb * s.x ^ (-2 : ℝ) := by
  intro eps he he'
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 2 + 8 * eps := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈8 * (h + 2) / eps⌉₊ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = K + 1 := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (h + 3) * 10 ^ (6 * r + 1) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((6 * r + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨x₀, hx₀⟩ := exists_log_le_rpow ((P + 2) * c * 2 + 100) (eps / 8) (by positivity)
    (by positivity)
  refine ⟨2 * 2 ^ ⌈1242 / eps⌉₊ + 4, x₀, by positivity, fun s hs hx n L₂ hn1 hn2 hL => ?_⟩
  have ehG : Formalism.MainNotions.G.hG s = h := by rw [hh, ← hs]; rfl
  have eKG : Formalism.MainNotions.G.KG s = K := by rw [hK, ← ehG, ← hs]; rfl
  have erG : Formalism.MainNotions.G.rG s = r := by rw [hr, ← eKG]; rfl
  have eδ : s.delta1 = s.x ^ (-(eps / 8)) := by rw [← hs]; rfl
  rw [ehG] at hn2
  rw [ehG, eKG, erG]
  have hx1 := s.one_lt_alt
  have hbig := hx₀ _ hx
  generalize s.delta1 = δ at *
  generalize s.x = x at *
  have hxp : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ (eps / 8) := ⟨_, rfl⟩
  rw [← hy] at hbig
  have hPc : 0 < (P + 2) * c * 2 := by positivity
  have hy100 : 100 ≤ y := by
    have := mul_nonneg hPc.le hlog
    linarith only [this, hbig, hlog, hPc]
  have hδy : δ = y⁻¹ := by rw [eδ, hy, Real.rpow_neg hxp.le]
  have hδ0 : 0 < δ := by rw [hδy]; positivity
  have hδ1 : δ ≤ 1 / 100 := by
    rw [hδy, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hy100
  have hMe : (h + 3) * Real.log x / (10 : ℝ) ^ (-((6 * r + 1 : ℕ) : ℤ)) = P * Real.log x := by
    rw [zpow_neg, zpow_natCast, hP, div_inv_eq_mul]; ring
  have hM1 : P * Real.log x ≤ (Formalism.MainNotions.G.orbitSmallMultiplicity r h x : ℝ) := by
    unfold Formalism.MainNotions.G.orbitSmallMultiplicity; rw [hMe]; exact Nat.le_ceil _
  have hM2 : (Formalism.MainNotions.G.orbitSmallMultiplicity r h x : ℝ) ≤ P * Real.log x + 1 := by
    unfold Formalism.MainNotions.G.orbitSmallMultiplicity; rw [hMe]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hkey : ∀ T : ℝ, T ≤ Real.exp (-((h + 2) * Real.log x)) → (n : ℝ) * T ≤ 2 * x ^ (-2 : ℝ) := by
    intro T hT
    have e : Real.exp (-((h + 2) * Real.log x)) = x ^ (-(h + 2)) := by
      rw [Real.rpow_def_of_pos hxp]; congr 1; ring
    rw [e] at hT
    calc (n : ℝ) * T ≤ n * x ^ (-(h + 2)) := mul_le_mul_of_nonneg_left hT hn0
      _ ≤ 2 * x ^ h * x ^ (-(h + 2)) := mul_le_mul_of_nonneg_right hn2 (by positivity)
      _ = 2 * x ^ (-2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hxp]; congr 2; ring
  constructor
  · have hu : (Formalism.MainNotions.G.goodU δ : ℝ) ≤ 2 * y := by
      unfold Formalism.MainNotions.G.goodU
      have e : 1 / δ = y := by rw [hδy, one_div, inv_inv]
      rw [e]
      have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ y by linarith)).le
      linarith
    have hyy : y * y = x ^ (eps / 4) := by
      rw [hy, ← Real.rpow_add hxp]; congr 1; ring
    have hM3 : (Formalism.MainNotions.G.orbitSmallMultiplicity r h x : ℝ) + 1 ≤ (P + 2) * (Real.log x + 1) := by
      linarith only [hM2, hlog, hP0]
    have : ((Formalism.MainNotions.G.orbitSmallMultiplicity r h x : ℝ) + 1) * (c * (Formalism.MainNotions.G.goodU δ : ℝ)) ≤ n := by
      calc ((Formalism.MainNotions.G.orbitSmallMultiplicity r h x : ℝ) + 1) * (c * (Formalism.MainNotions.G.goodU δ : ℝ))
          ≤ ((P + 2) * (Real.log x + 1)) * (c * (2 * y)) :=
            mul_le_mul hM3 (mul_le_mul_of_nonneg_left hu hc0.le) (by positivity) (by positivity)
        _ = ((P + 2) * c * 2 * (Real.log x + 1)) * y := by ring
        _ ≤ y * y := mul_le_mul_of_nonneg_right (by linarith only [hbig, hlog]) (by linarith only [hy100])
        _ ≤ n := by rw [hyy]; exact hn1
    rw [hc] at this
    exact_mod_cast this
  · have t1 : (n : ℝ) * δ ^ K ≤ 2 * x ^ (-2 : ℝ) := by
      apply hkey
      have e : δ ^ K = Real.exp (-(eps / 8 * K * Real.log x)) := by
        rw [eδ, ← Real.rpow_mul_natCast hxp.le, Real.rpow_def_of_pos hxp]; congr 1; ring
      rw [e]
      refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hlog))
      have : 8 * (h + 2) / eps ≤ (K : ℝ) := by rw [hK]; exact Nat.le_ceil _
      rw [div_le_iff₀ he] at this
      linarith
    have c1 : (L₂.choose K : ℝ) ≤ 2 ^ ⌈1242 / eps⌉₊ := by
      have a1 : L₂ ≤ ⌈1242 / eps⌉₊ := by
        have := hL.trans (Nat.le_ceil _)
        exact_mod_cast this
      have a2 : L₂.choose K ≤ 2 ^ ⌈1242 / eps⌉₊ :=
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) a1)
      exact_mod_cast a2
    have t1' : (n : ℝ) * (L₂.choose K : ℝ) * δ ^ K ≤ 2 ^ ⌈1242 / eps⌉₊ * (2 * x ^ (-2 : ℝ)) := by
      calc (n : ℝ) * (L₂.choose K : ℝ) * δ ^ K = (L₂.choose K : ℝ) * (n * δ ^ K) := by ring
        _ ≤ _ := mul_le_mul c1 t1 (by positivity) (by positivity)
    have t2 : (n : ℝ) * (1 - Formalism.G0.markedBound δ r (Formalism.MainNotions.G.goodU δ)) ^ Formalism.MainNotions.G.orbitSmallMultiplicity r h x ≤
        2 * x ^ (-2 : ℝ) := by
      apply hkey
      obtain ⟨m1, m2⟩ := markedBound_bounds δ r hδ0 hδ1
      obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 / 10 : ℝ) ^ (6 * r + 1) := ⟨_, rfl⟩
      rw [← hq] at m1
      have hq0 : 0 < q := by rw [hq]; positivity
      have hPq : P * q = h + 3 := by
        rw [hP, hq, mul_assoc, ← mul_pow]; norm_num
      have a1 : 1 - Formalism.G0.markedBound δ r (Formalism.MainNotions.G.goodU δ) ≤ Real.exp (-q) := by
        have := Real.add_one_le_exp (-q)
        linarith
      calc _ ≤ Real.exp (-q) ^ Formalism.MainNotions.G.orbitSmallMultiplicity r h x := pow_le_pow_left₀ (by linarith) a1 _
        _ = Real.exp ((Formalism.MainNotions.G.orbitSmallMultiplicity r h x : ℝ) * -q) := by rw [Real.exp_nat_mul]
        _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have a2 := mul_le_mul_of_nonneg_right hM1 hq0.le
          have a3 : P * Real.log x * q = (h + 3) * Real.log x := by rw [← hPq]; ring
          linarith only [a2, a3, hlog]
    have t3 : (n : ℝ) * Formalism.G0.binUpper (Formalism.MainNotions.G.goodG' r δ h x) δ
        (Formalism.MainNotions.G.orbitWindowCount r δ h x - 1) ≤ 2 * x ^ (-2 : ℝ) := by
      apply hkey
      unfold Formalism.MainNotions.G.orbitWindowCount
      rw [Nat.add_sub_cancel]
      have b0 := Nat.le_ceil (max (6 * Real.exp 1 * (Formalism.MainNotions.G.goodG' r δ h x : ℝ) * δ)
        ((h + 3) * Real.logb 2 x))
      refine (binUpper_le _ _ δ hδ0.le (by linarith) ((le_max_left _ _).trans b0)).trans ?_
      refine Real.exp_le_exp.2 (neg_le_neg (le_trans ?_ ((le_max_right _ _).trans b0)))
      have l2 : Real.log x ≤ Real.logb 2 x := by
        unfold Real.logb
        have p1 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have p2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        rw [le_div_iff₀ p1]
        exact mul_le_of_le_one_right hlog p2
      exact mul_le_mul (by linarith only) l2 hlog (by linarith only [hh0])
    linarith only [t1', t2, t3]
end GlobalTheory.OrbitTerms
