-- Prove2me | solution 1 for SignOpNorm.thm1_k1_test_functions
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T19:13:19.1679+00:00
-- url     : https://prove2.me/submissions/b338d561-fc96-47da-ba2a-2a4223c2b8cb

import Definitions.hex_62.hex_87.Def_SignOpNorm_TestFunctions
import Theorems.hex_e6.hex_02.Thm_SignOpNorm_lemma2_reduction_to_h
open SignOpNorm

theorem solution (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    IsCk 1 (fEps ε) ∧ (∀ x ∈ I, iderivI 1 (fEps ε) x = phiEps ε x) ∧
    (∀ x : ℝ, fEps ε (-x) = -fEps ε x) ∧
    (∀ x ∈ I, |iderivI 1 (fEps ε) x| ≤ b0) ∧ (∀ x ∈ I, |fEps ε x| ≤ a0) ∧
    0 < normCk 1 (fEps ε) ∧ normCk 1 (fEps ε) ≤ 1 ∧
    M - 2 * b0 * ε ≤ J (fEps ε) ∧ M - 2 * ε ≤ J (fEps ε) ∧ 0 < J (fEps ε) ∧
    (M - 2 * ε) * normCk 1 (fEps ε) ≤ |J (fEps ε)| := by
  /- Constants: `s = √3`, `c₀ = s - 1`, `b₀ s = 1`, `a₀ + b₀ = 1`, `M = 4 - 2s`. -/
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsU : Real.sqrt 3 < 7 / 4 := by nlinarith
  have hsL : 3 / 2 < Real.sqrt 3 := by nlinarith
  have hc0 : c0 = Real.sqrt 3 - 1 := rfl
  have hspos : 0 < Real.sqrt 3 := by linarith
  have hb0 : b0 * Real.sqrt 3 = 1 := by unfold b0; field_simp
  have hb0pos : 0 < b0 := by unfold b0; positivity
  have hb0le : b0 ≤ 1 := by nlinarith
  have ha0 : a0 = b0 * c0 := rfl
  have hM : M = 4 - 2 * Real.sqrt 3 := by
    show c0 ^ 2 = _
    rw [hc0]
    linear_combination hs3
  have hab : a0 + b0 = 1 := by
    rw [ha0, hc0]
    linear_combination hb0
  have hc0pos : 0 < c0 := by rw [hc0]; linarith
  have hc0lt : c0 < 1 := by rw [hc0]; linarith
  have hd : 0 < c0 - ε := by rw [hc0]; linarith
  have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  /- Properties of `φ_ε`. -/
  have hφc : Continuous (phiEps ε) := by
    show Continuous (fun t => b0 * max 0 (min 1 ((c0 - |t|) / ε)))
    exact continuous_const.mul (continuous_const.max
      (continuous_const.min ((continuous_const.sub continuous_abs).div_const ε)))
  have hφnn : ∀ t, 0 ≤ phiEps ε t := fun t => mul_nonneg hb0pos.le (le_max_left _ _)
  have hφle : ∀ t, phiEps ε t ≤ b0 := fun t => by
    unfold phiEps
    have h1 : max 0 (min 1 ((c0 - |t|) / ε)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    nlinarith
  have hφtop : ∀ t, |t| ≤ c0 - ε → phiEps ε t = b0 := fun t ht => by
    unfold phiEps
    have h1 : 1 ≤ (c0 - |t|) / ε := by rw [le_div_iff₀ hε]; linarith
    rw [min_eq_left h1, max_eq_right zero_le_one, mul_one]
  have hφzero : ∀ t, c0 ≤ |t| → phiEps ε t = 0 := fun t ht => by
    unfold phiEps
    have h1 : (c0 - |t|) / ε ≤ 0 := by rw [div_le_iff₀ hε]; linarith
    rw [max_eq_left (le_trans (min_le_right _ _) h1), mul_zero]
  have hφeven : ∀ t, phiEps ε (-t) = phiEps ε t := fun t => by
    unfold phiEps
    rw [abs_neg]
  /- `f_ε' = φ_ε` everywhere, so `f_ε ∈ C^1`. -/
  have hFd : ∀ x, HasDerivAt (fEps ε) (phiEps ε x) x := fun x =>
    (hφc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hFderiv : deriv (fEps ε) = phiEps ε := funext fun x => (hFd x).deriv
  have hFcd : ContDiff ℝ 1 (fEps ε) := by
    rw [contDiff_one_iff_deriv, hFderiv]
    exact ⟨fun x => (hFd x).differentiableAt, hφc⟩
  have hC : IsCk 1 (fEps ε) := by
    unfold IsCk
    rw [Nat.cast_one]
    exact hFcd.contDiffOn
  have hD1 : ∀ x ∈ I, iderivI 1 (fEps ε) x = phiEps ε x := fun x hx => by
    simp only [iderivI, iteratedDerivWithin_one]
    exact (hFd x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) x hx)
  /- Oddness. -/
  have hodd : ∀ x, fEps ε (-x) = -fEps ε x := fun x => by
    unfold fEps
    have h1 : ∫ t in (0 : ℝ)..x, phiEps ε (-t) = ∫ t in (-x)..(-0), phiEps ε t :=
      intervalIntegral.integral_comp_neg _
    simp only [hφeven, neg_zero] at h1
    rw [h1, intervalIntegral.integral_symm 0 (-x), neg_neg]
  /- Values and bounds of `f_ε` on `[0, ∞)`. -/
  have hFadd : ∀ x y, fEps ε y = fEps ε x + ∫ t in x..y, phiEps ε t := fun x y => by
    unfold fEps
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hφc.intervalIntegrable 0 x) (hφc.intervalIntegrable x y)).symm
  have hFnn : ∀ x, 0 ≤ x → 0 ≤ fEps ε x := fun x hx =>
    intervalIntegral.integral_nonneg hx (fun t _ => hφnn t)
  have hFconst : ∀ x, 0 ≤ x → x ≤ c0 - ε → fEps ε x = b0 * x := fun x hx0 hx => by
    unfold fEps
    rw [intervalIntegral.integral_congr (g := fun _ => b0) (fun t ht => by
      rw [Set.uIcc_of_le hx0] at ht
      exact hφtop t (by rw [abs_of_nonneg ht.1]; linarith [ht.2]))]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hFle_lin : ∀ x, 0 ≤ x → fEps ε x ≤ b0 * x := fun x hx => by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := phiEps ε) (g := fun _ => b0) hx
      (hφc.intervalIntegrable 0 x) (continuous_const.intervalIntegrable 0 x) (fun t _ => hφle t)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    unfold fEps
    linarith
  have hFtail : ∀ x, c0 ≤ x → fEps ε x = fEps ε c0 := fun x hx => by
    rw [hFadd c0 x, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
      rw [Set.uIcc_of_le hx] at ht
      exact hφzero t (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1))]
    simp
  have hFa0 : ∀ x, 0 ≤ x → fEps ε x ≤ a0 := fun x hx => by
    rw [ha0]
    rcases le_total x c0 with h | h
    · have := hFle_lin x hx
      nlinarith
    · rw [hFtail x h]
      have := hFle_lin c0 hc0pos.le
      linarith
  have hFabs : ∀ x ∈ I, |fEps ε x| ≤ a0 := fun x hx => by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg (hFnn x h)]
      exact hFa0 x h
    · have h1 := hFnn (-x) (by linarith)
      have h2 := hFa0 (-x) (by linarith)
      rw [hodd] at h1 h2
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hD1abs : ∀ x ∈ I, |iderivI 1 (fEps ε) x| ≤ b0 := fun x hx => by
    rw [hD1 x hx, abs_of_nonneg (hφnn x)]
    exact hφle x
  /- The norm `N_1(f_ε) = a_0 + a_1`. -/
  have hd0 : iderivI 0 (fEps ε) = fEps ε := iteratedDerivWithin_zero
  have hN : normCk 1 (fEps ε) = supNormDeriv 0 (fEps ε) + supNormDeriv 1 (fEps ε) := by
    simp only [normCk, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hIne : (I).Nonempty := ⟨0, h0I⟩
  have hbdd0 : BddAbove ((fun x => |iderivI 0 (fEps ε) x|) '' I) := by
    refine ⟨a0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    show |iderivI 0 (fEps ε) x| ≤ a0
    rw [hd0]
    exact hFabs x hx
  have hbdd1 : BddAbove ((fun x => |iderivI 1 (fEps ε) x|) '' I) := by
    refine ⟨b0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hD1abs x hx
  have hS0le : supNormDeriv 0 (fEps ε) ≤ a0 := by
    unfold supNormDeriv
    apply csSup_le (hIne.image _)
    rintro _ ⟨x, hx, rfl⟩
    show |iderivI 0 (fEps ε) x| ≤ a0
    rw [hd0]
    exact hFabs x hx
  have hS1le : supNormDeriv 1 (fEps ε) ≤ b0 := by
    unfold supNormDeriv
    apply csSup_le (hIne.image _)
    rintro _ ⟨x, hx, rfl⟩
    exact hD1abs x hx
  have hS0nn : 0 ≤ supNormDeriv 0 (fEps ε) := by
    unfold supNormDeriv
    exact le_csSup_of_le hbdd0 ⟨0, h0I, rfl⟩ (abs_nonneg _)
  have hS1ge : b0 ≤ supNormDeriv 1 (fEps ε) := by
    unfold supNormDeriv
    have hv : |iderivI 1 (fEps ε) 0| = b0 := by
      rw [hD1 0 h0I, hφtop 0 (by rw [abs_zero]; linarith), abs_of_pos hb0pos]
    calc b0 = |iderivI 1 (fEps ε) 0| := hv.symm
      _ ≤ _ := le_csSup hbdd1 ⟨0, h0I, rfl⟩
  have hNpos : 0 < normCk 1 (fEps ε) := by rw [hN]; linarith
  have hNle : normCk 1 (fEps ε) ≤ 1 := by rw [hN]; linarith
  /- Lower bound for `J(f_ε)` via Lemma 2: `J = ∫_0^1 h`, `h(x) = 2 f_ε(x) ≥ 2 b₀ min(x, d)`. -/
  set d := c0 - ε with hd_def
  have hd1 : d ≤ 1 := by linarith
  obtain ⟨hhc, -, -, hJ⟩ := lemma2_reduction_to_h (fEps ε) hFcd.continuous.continuousOn
  have hhI : IntervalIntegrable (hfun (fEps ε)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hhc
  have hgc : Continuous (fun x : ℝ => 2 * b0 * min x d) :=
    continuous_const.mul (continuous_id.min continuous_const)
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2 * b0 * min x d ≤ hfun (fEps ε) x := by
    intro x hx
    have hh : hfun (fEps ε) x = 2 * fEps ε x := by
      unfold hfun
      rw [hodd]
      ring
    rw [hh]
    rcases le_total x d with h | h
    · rw [min_eq_left h, hFconst x hx.1 h]
      ring_nf
      rfl
    · rw [min_eq_right h, hFadd d x, hFconst d hd.le le_rfl]
      have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) h (fun t _ => hφnn t)
      nlinarith
  have hgint : ∫ x in (0 : ℝ)..1, 2 * b0 * min x d = b0 * d ^ 2 + 2 * b0 * d * (1 - d) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := d)
      (hgc.intervalIntegrable 0 d) (hgc.intervalIntegrable d 1)]
    rw [intervalIntegral.integral_congr (a := 0) (b := d) (g := fun x => 2 * b0 * x)
      (fun x hx => by
        rw [Set.uIcc_of_le hd.le] at hx
        show 2 * b0 * min x d = 2 * b0 * x
        rw [min_eq_left hx.2])]
    rw [intervalIntegral.integral_congr (a := d) (b := 1) (g := fun _ => 2 * b0 * d)
      (fun x hx => by
        rw [Set.uIcc_of_le hd1] at hx
        show 2 * b0 * min x d = 2 * b0 * d
        rw [min_eq_right hx.1])]
    rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hJge : b0 * d ^ 2 + 2 * b0 * d * (1 - d) ≤ J (fEps ε) := by
    rw [hJ, ← hgint]
    exact intervalIntegral.integral_mono_on zero_le_one (hgc.intervalIntegrable 0 1) hhI hpt
  have key : b0 * d ^ 2 + 2 * b0 * d * (1 - d) - (M - 2 * b0 * ε) = b0 * ε * (2 * c0 - ε) := by
    rw [hd_def, hM, hc0]
    linear_combination b0 * hs3 + (4 - 2 * Real.sqrt 3) * hb0
  have hJ1 : M - 2 * b0 * ε ≤ J (fEps ε) := by
    have : 0 ≤ b0 * ε * (2 * c0 - ε) :=
      mul_nonneg (mul_nonneg hb0pos.le hε.le) (by linarith)
    linarith
  have hJ2 : M - 2 * ε ≤ J (fEps ε) := by nlinarith
  have hMε : 0 < M - 2 * ε := by rw [hM]; linarith
  have hJpos : 0 < J (fEps ε) := by linarith
  refine ⟨hC, hD1, hodd, hD1abs, hFabs, hNpos, hNle, hJ1, hJ2, hJpos, ?_⟩
  rw [abs_of_pos hJpos]
  have : (M - 2 * ε) * normCk 1 (fEps ε) ≤ (M - 2 * ε) * 1 :=
    mul_le_mul_of_nonneg_left hNle hMε.le
  linarith
