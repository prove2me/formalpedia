-- Prove2me | solution 1 for SignOpNorm.lemma8_landau
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T19:24:30.221496+00:00
-- url     : https://prove2.me/submissions/ee582bdd-56da-4bb7-a784-76e82eceff25

import Theorems.hex_1a.hex_7d.Thm_SignOpNorm_lemma4_C1_lipschitz
open SignOpNorm

theorem solution (f : ℝ → ℝ) (hf : IsCk 2 f) (a c : ℝ)
    (ha : ∀ x ∈ I, |f x| ≤ a) (hc : ∀ x ∈ I, |iderivI 2 f x| ≤ c) :
    ∀ x ∈ I, |iderivI 1 f x| ≤ a + c := by
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have h1I : (1 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hm1I : (-1 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hf2 : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) f I := hf
  have hf1 : IsCk 1 f := hf2.of_le (by norm_num)
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hc 0 h0I)
  -- `g = f'` is `C^1` with `g' = f''`.
  have hgD : iderivI 1 f = derivWithin f I := iteratedDerivWithin_one
  have hg1 : IsCk 1 (iderivI 1 f) := by
    rw [hgD]
    exact hf2.derivWithin hU (by norm_num)
  have hgg : ∀ x, iderivI 1 (iderivI 1 f) x = iderivI 2 f x := fun x => by
    rw [hgD]
    show iteratedDerivWithin 1 (derivWithin f I) I x = iteratedDerivWithin (1 + 1) f I x
    rw [iteratedDerivWithin_one, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hgc : ContinuousOn (iderivI 1 f) I :=
    (show ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (iderivI 1 f) I from hg1).continuousOn
  -- Lemma 4 for `f` (FTC) and for `g` (`g` is `c`-Lipschitz).
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hFTC : ∀ x ∈ I, ∀ y ∈ I, f y - f x = ∫ t in x..y, iderivI 1 f t := fun x hx y hy =>
    (lemma4_C1_lipschitz f hf1 B (fun t ht => by rw [← Real.norm_eq_abs]; exact hB t ht)
      x hx y hy).1
  have hgL : ∀ x ∈ I, ∀ y ∈ I, |iderivI 1 f y - iderivI 1 f x| ≤ c * |y - x| :=
    fun x hx y hy => (lemma4_C1_lipschitz (iderivI 1 f) hg1 c
      (fun t ht => by rw [hgg]; exact hc t ht) x hx y hy).2
  intro x hx
  -- `∫_u^v (g t - g x) dt = f v - f u - (v - u) g x`.
  have hrep : ∀ u ∈ I, ∀ v ∈ I,
      ∫ t in u..v, (iderivI 1 f t - iderivI 1 f x) = f v - f u - (v - u) * iderivI 1 f x := by
    intro u hu v hv
    have i1 : IntervalIntegrable (iderivI 1 f) MeasureTheory.volume u v :=
      ContinuousOn.intervalIntegrable (hgc.mono (Set.uIcc_subset_Icc hu hv))
    have i2 : IntervalIntegrable (fun _ : ℝ => iderivI 1 f x) MeasureTheory.volume u v :=
      continuous_const.intervalIntegrable u v
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const, smul_eq_mul,
      ← hFTC u hu v hv]
  -- `|∫_u^v (g t - g x) dt| ≤ ∫_u^v G` whenever `|g t - g x| ≤ G t` on `[u, v]`.
  have hpiece : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → ∀ G : ℝ → ℝ, Continuous G →
      (∀ t ∈ Set.Icc u v, |iderivI 1 f t - iderivI 1 f x| ≤ G t) →
      |∫ t in u..v, (iderivI 1 f t - iderivI 1 f x)| ≤ ∫ t in u..v, G t := by
    intro u hu v hv huv G hG hle
    have i1 : IntervalIntegrable (fun t => |iderivI 1 f t - iderivI 1 f x|)
        MeasureTheory.volume u v :=
      ContinuousOn.intervalIntegrable
        (((hgc.mono (Set.uIcc_subset_Icc hu hv)).sub continuousOn_const).abs)
    exact (intervalIntegral.abs_integral_le_integral_abs huv).trans
      (intervalIntegral.integral_mono_on huv i1 (hG.intervalIntegrable u v) hle)
  -- Elementary integrals.
  have hint1 : ∀ u v w : ℝ, ∫ t in u..v, c * (t - w) = c * ((v - w) ^ 2 - (u - w) ^ 2) / 2 := by
    intro u v w
    have j1 : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume u v :=
      continuous_id.intervalIntegrable u v
    have j2 : IntervalIntegrable (fun _ : ℝ => w) MeasureTheory.volume u v :=
      continuous_const.intervalIntegrable u v
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub j1 j2, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint2 : ∀ u v w : ℝ, ∫ t in u..v, c * (w - t) = c * ((w - u) ^ 2 - (w - v) ^ 2) / 2 := by
    intro u v w
    have j1 : IntervalIntegrable (fun _ : ℝ => w) MeasureTheory.volume u v :=
      continuous_const.intervalIntegrable u v
    have j2 : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume u v :=
      continuous_id.intervalIntegrable u v
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub j1 j2, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- Right piece `[x, 1]` and left piece `[-1, x]`.
  have hR : |f 1 - f x - (1 - x) * iderivI 1 f x| ≤ c * (1 - x) ^ 2 / 2 := by
    rw [← hrep x hx 1 h1I]
    have := hpiece x hx 1 h1I hx.2 (fun t => c * (t - x))
      (continuous_const.mul (continuous_id.sub continuous_const)) (fun t ht => by
        have h := hgL x hx t ⟨by linarith [hx.1, ht.1], ht.2⟩
        rwa [abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t - x)] at h)
    rw [hint1] at this
    linarith
  have hL : |f x - f (-1) - (x - -1) * iderivI 1 f x| ≤ c * (x + 1) ^ 2 / 2 := by
    rw [← hrep (-1) hm1I x hx]
    have := hpiece (-1) hm1I x hx hx.1 (fun t => c * (x - t))
      (continuous_const.mul (continuous_const.sub continuous_id)) (fun t ht => by
        have h := hgL x hx t ⟨ht.1, by linarith [hx.2, ht.2]⟩
        rwa [abs_sub_comm t x, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ x - t)] at h)
    rw [hint2] at this
    have e : c * ((x - -1) ^ 2 - (x - x) ^ 2) / 2 = c * (x + 1) ^ 2 / 2 := by ring
    linarith
  -- Combine: `2 g(x) = (f(1) - f(-1)) - E₁ - E₂`.
  have r1 := abs_le.mp hR
  have r2 := abs_le.mp hL
  have a1 := abs_le.mp (ha 1 h1I)
  have a2 := abs_le.mp (ha (-1) hm1I)
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hcx : c * x ^ 2 ≤ c * 1 := mul_le_mul_of_nonneg_left hx2 hc0
  have hsum : c * (1 - x) ^ 2 / 2 + c * (x + 1) ^ 2 / 2 = c + c * x ^ 2 := by ring
  rw [abs_le]
  constructor <;> nlinarith
