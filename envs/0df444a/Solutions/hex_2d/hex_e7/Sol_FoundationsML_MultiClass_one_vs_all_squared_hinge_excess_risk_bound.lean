-- Prove2me | solution 1 for FoundationsML.MultiClass.one_vs_all_squared_hinge_excess_risk_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:05:41.910398+00:00
-- url     : https://prove2.me/submissions/87214171-29eb-4d85-ac23-f3d56043bb8c

import Mathlib
import Theorems.hex_e8.hex_c0.Thm_FoundationsML_MultiClass_one_vs_all_convex_excess_risk_bound

open MeasureTheory Finset Filter Topology FoundationsML.MultiClass

namespace ZSHAux

lemma hasDerivAt_max_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]; norm_num
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_abs.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards with t
    simp only [zero_add, max_self, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    norm_num
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht]; simp
    · rw [max_eq_left ht.le]
      simp only [abs_mul, abs_inv, abs_of_pos ht, abs_of_pos (pow_pos ht 2)]
      rw [sq, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  · rw [max_eq_left h.le]
    refine ((hasDerivAt_pow 2 x).congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

lemma hasDerivAt_sqhinge (z : ℝ) :
    HasDerivAt (fun y : ℝ => (max (1 - y) 0) ^ 2) (-(2 * max (1 - z) 0)) z := by
  have hin : HasDerivAt (fun y : ℝ => 1 - y) (-1) z := (hasDerivAt_id z).const_sub 1
  have := (hasDerivAt_max_sq (1 - z)).comp z hin
  exact this.congr_deriv (by ring)

lemma inf_val (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (⨅ s : ℝ, (r * (max (1 - s) 0) ^ 2 + (1 - r) * (max (1 - -s) 0) ^ 2)) = 4 * r * (1 - r) := by
  have hbdd : BddBelow (Set.range fun s : ℝ =>
      r * (max (1 - s) 0) ^ 2 + (1 - r) * (max (1 - -s) 0) ^ 2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    have := sq_nonneg (max (1 - s) 0); have := sq_nonneg (max (1 - -s) 0)
    nlinarith
  apply le_antisymm
  · refine (ciInf_le hbdd (2 * r - 1)).trans (le_of_eq ?_)
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · refine le_ciInf fun s => ?_
    rcases le_or_gt s (-1) with hs | hs
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      have h4 : 4 ≤ (1 - s) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 h0, mul_nonneg h0 h0]
    rcases le_or_gt 1 s with hs' | hs'
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      have h4 : 4 ≤ (1 - -s) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℝ) ≤ 1 - r),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - r) (by linarith : (0:ℝ) ≤ 1 - r)]
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      nlinarith [sq_nonneg (s + 1 - 2 * r)]

end ZSHAux

open ZSHAux

theorem solution {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : ℕ} (hK : 0 < K) (η : X → Fin K → ℝ) (hη0 : ∀ x c, 0 ≤ η x c)
    (hη1 : ∀ x, ∑ c, η x c = 1) (hηm : ∀ c, Measurable fun x => η x c)
    (f : X → Fin K → ℝ)
    (T : X → Fin K) (hTm : Measurable T) (hT : ∀ x c, f x c ≤ f x (T x)) :
    let φ : ℝ → ℝ := fun z => (max (1 - z) 0) ^ 2
    let ΔW : X → ℝ := fun x =>
      ∑ c, ((η x c * φ (f x c) + (1 - η x c) * φ (-f x c)) - 4 * η x c * (1 - η x c))
    let e : X → ℝ := fun x =>
      univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x (T x)
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 → (⨅ s : ℝ, (r * φ s + (1 - r) * φ (-s))) = 4 * r * (1 - r)) ∧
    (∀ x, 0 ≤ e x ∧ 2 * e x ^ 2 ≤ ΔW x) ∧
    (Integrable ΔW μ → ∫ x, e x ∂μ ≤ Real.sqrt ((∫ x, ΔW x ∂μ) / 2)) := by
  intro φ ΔW e
  have hφd : ∀ z, HasDerivAt φ (-(2 * max (1 - z) 0)) z := hasDerivAt_sqhinge
  have hdiff : Differentiable ℝ φ := fun z => (hφd z).differentiableAt
  have hderiv : ∀ z, deriv φ z = -(2 * max (1 - z) 0) := fun z => (hφd z).deriv
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    intro a _ b _ hab
    rw [hderiv, hderiv]
    have : max (1 - b) 0 ≤ max (1 - a) 0 := max_le_max (by linarith) le_rfl
    linarith
  have hbdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨z, rfl⟩; exact sq_nonneg _⟩
  have hd0 : deriv φ 0 < 0 := by rw [hderiv]; norm_num
  have hval : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (⨅ s : ℝ, (r * φ s + (1 - r) * φ (-s))) = 4 * r * (1 - r) :=
    fun r h0 h1 => inf_val r h0 h1
  set V : ℝ → ℝ := fun r => ⨅ s : ℝ, (r * φ s + (1 - r) * φ (-s)) with hVdef
  set cφ : ℝ := Real.sqrt (1 / 2) with hcφdef
  have hcφ2 : cφ ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hcφ : 0 < cφ := Real.sqrt_pos.2 (by norm_num)
  have hc : ∀ q q' : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ q' → q' ≤ 1 →
      (q - q') ^ 2 ≤ cφ ^ 2 * (2 * V ((q + q') / 2) - V q - V q') := by
    intro q q' h0 h1 h0' h1'
    simp only [hVdef]
    rw [hval q h0 h1, hval q' h0' h1', hval _ (by linarith) (by linarith), hcφ2]
    nlinarith [sq_nonneg (q - q')]
  have hmain := one_vs_all_convex_excess_risk_bound μ hK η hη0 hη1 hηm φ hconv hdiff hbdd hd0
    V (fun r => rfl) cφ hcφ hc f T hTm hT
  dsimp only at hmain
  have hη1' : ∀ x c, η x c ≤ 1 := by
    intro x c
    rw [← hη1 x]; exact Finset.single_le_sum (fun k _ => hη0 x k) (mem_univ c)
  have hΔeq : (fun x => ∑ c, ((η x c * φ (f x c) + (1 - η x c) * φ (-f x c)) - V (η x c))) =
      ΔW := by
    funext x
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hVdef]
    rw [hval _ (hη0 x c) (hη1' x c)]
  rw [hΔeq] at hmain
  refine ⟨hval, fun x => ⟨(hmain.2.1 x).1, ?_⟩, fun hΔi => ?_⟩
  · have h1 := (hmain.2.1 x).2
    have h2 := congrFun hΔeq x
    rw [h2, hcφ2] at h1
    show 2 * (univ.sup' _ (η x) - η x (T x)) ^ 2 ≤ ΔW x
    linarith
  · have := hmain.2.2 hΔi
    rw [hcφdef, ← Real.sqrt_mul (by norm_num)] at this
    convert this using 2
    ring
