-- Prove2me | solution 1 for CapacitatedInventory.Discounted.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:37:01.789925+00:00
-- url     : https://prove2.me/submissions/dfa39f24-bc16-4eb7-bf04-6e280ea975b7

import Mathlib
import Definitions.hex_71.hex_b0.Def_CapacitatedInventory_Discounted_InfiniteHorizon
import Definitions.hex_a8.hex_2a.Def_CapacitatedInventory_Discounted_FiniteHorizon

section  -- helper module InvCore
open MeasureTheory Filter Topology Set

namespace InvCore

/-- Nice functions: convex, C¹, nonnegative, polynomially bounded. -/
def Nice (p : ℕ) (v : ℝ → ℝ) : Prop :=
  ConvexOn ℝ univ v ∧ ContDiff ℝ 1 v ∧ (∀ x, 0 ≤ v x) ∧ ∃ K, 0 ≤ K ∧ ∀ x, v x ≤ K * (1 + |x|) ^ p

lemma one_add_abs_sub_le (y d : ℝ) : 1 + |y - d| ≤ (1 + |y|) * (1 + |d|) := by
  have := abs_sub y d
  nlinarith [abs_nonneg y, abs_nonneg d, mul_nonneg (abs_nonneg y) (abs_nonneg d)]

lemma pow_shift_le (p : ℕ) (y d : ℝ) : (1 + |y - d|) ^ p ≤ (1 + |y|) ^ p * (1 + |d|) ^ p := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (one_add_abs_sub_le y d) _

lemma deriv_bound {p : ℕ} {v : ℝ → ℝ} (hv : Nice p v) :
    ∃ K, 0 ≤ K ∧ ∀ z, |deriv v z| ≤ K * (1 + |z|) ^ p := by
  obtain ⟨hcv, hcd, hnn, K, hK0, hK⟩ := hv
  have hd : Differentiable ℝ v := hcd.differentiable one_ne_zero
  refine ⟨K * 2 ^ p, by positivity, fun z => ?_⟩
  have b1 : ∀ w, |w - z| ≤ 1 → v w ≤ K * 2 ^ p * (1 + |z|) ^ p := by
    intro w hw
    have h1 : 1 + |w| ≤ 2 * (1 + |z|) := by
      have := abs_sub_abs_le_abs_sub w z
      linarith [abs_nonneg z]
    calc v w ≤ K * (1 + |w|) ^ p := hK w
      _ ≤ K * (2 * (1 + |z|)) ^ p := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hup : deriv v z ≤ v (z + 1) - v z := by
    have := hcv.deriv_le_slope (mem_univ z) (mem_univ (z + 1)) (by linarith) (hd z)
    simpa [slope_def_field] using this
  have hlo : v z - v (z - 1) ≤ deriv v z := by
    have := hcv.slope_le_deriv (mem_univ (z - 1)) (mem_univ z) (by linarith) (hd z)
    simpa [slope_def_field] using this
  have e1 := b1 (z + 1) (by simp)
  have e2 := b1 (z - 1) (by simp)
  have := hnn z; have := hnn (z + 1); have := hnn (z - 1)
  rw [abs_le]; constructor <;> linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℕ}

lemma integrable_shift {v : ℝ → ℝ} (hc : Continuous v) {K : ℝ}
    (hK : ∀ x, |v x| ≤ K * (1 + |x|) ^ p) (hint : Integrable (fun d => (1 + |d|) ^ p) μ) (y : ℝ) :
    Integrable (fun d => v (y - d)) μ := by
  refine Integrable.mono' ((hint.const_mul (K * (1 + |y|) ^ p))) ?_ ?_
  · exact (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun d => ?_
    rw [Real.norm_eq_abs]
    have hK0 : 0 ≤ K := by
      have h0 := hK 0; simp at h0; linarith [abs_nonneg (v 0)]
    calc |v (y - d)| ≤ K * (1 + |y - d|) ^ p := hK _
      _ ≤ K * ((1 + |y|) ^ p * (1 + |d|) ^ p) := by gcongr; exact pow_shift_le p y d
      _ = _ := by ring

/-- Main expectation lemma: if `v` is nice then `y ↦ ∫ v (y - d)` is nice, with derivative
`∫ v' (y - d)`. -/
lemma expect_nice {v : ℝ → ℝ} (hv : Nice p v) (hint : Integrable (fun d => (1 + |d|) ^ p) μ) :
    (∀ y, Integrable (fun d => v (y - d)) μ) ∧
    (∀ y, HasDerivAt (fun y => ∫ d, v (y - d) ∂μ) (∫ d, deriv v (y - d) ∂μ) y) ∧
    Continuous (fun y => ∫ d, deriv v (y - d) ∂μ) ∧
    Nice p (fun y => ∫ d, v (y - d) ∂μ) := by
  obtain ⟨K', hK'0, hK'⟩ := deriv_bound hv
  obtain ⟨hcv, hcd, hnn, K, hK0, hK⟩ := hv
  have hd : Differentiable ℝ v := hcd.differentiable one_ne_zero
  have hdc : Continuous (deriv v) := (contDiff_one_iff_deriv.mp hcd).2
  have hKabs : ∀ x, |v x| ≤ K * (1 + |x|) ^ p := fun x => by
    rw [abs_of_nonneg (hnn x)]; exact hK x
  have hI := integrable_shift hcd.continuous hKabs hint
  have hI' := integrable_shift hdc hK' hint
  -- local bound
  have hloc : ∀ y, ∀ y' ∈ Metric.ball y 1, ∀ d, ‖deriv v (y' - d)‖ ≤
      K' * (2 + |y|) ^ p * (1 + |d|) ^ p := by
    intro y y' hy' d
    rw [Real.norm_eq_abs]
    have h1 : 1 + |y'| ≤ 2 + |y| := by
      rw [Metric.mem_ball, Real.dist_eq] at hy'
      have := abs_sub_abs_le_abs_sub y' y
      linarith
    calc |deriv v (y' - d)| ≤ K' * (1 + |y' - d|) ^ p := hK' _
      _ ≤ K' * ((1 + |y'|) ^ p * (1 + |d|) ^ p) := by gcongr; exact pow_shift_le p y' d
      _ ≤ K' * ((2 + |y|) ^ p * (1 + |d|) ^ p) := by gcongr
      _ = _ := by ring
  have hderiv : ∀ y, HasDerivAt (fun y => ∫ d, v (y - d) ∂μ) (∫ d, deriv v (y - d) ∂μ) y := by
    intro y
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := y)
      (F := fun y d => v (y - d)) (F' := fun y d => deriv v (y - d))
      (bound := fun d => K' * (2 + |y|) ^ p * (1 + |d|) ^ p) (Metric.ball_mem_nhds y one_pos)
      (Eventually.of_forall fun y' =>
        (hcd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (hI y) ((hdc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun d y' hy' => hloc y y' hy' d) (hint.const_mul _)
      (Eventually.of_forall fun d y' _ => (hd (y' - d)).hasDerivAt.comp_sub_const y' d)
    exact this.2
  have hcont : Continuous (fun y => ∫ d, deriv v (y - d) ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro y
    apply continuousAt_of_dominated (bound := fun d => K' * (2 + |y|) ^ p * (1 + |d|) ^ p)
    · exact Eventually.of_forall fun y' =>
        (hdc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds y one_pos] with y' hy'
      exact Eventually.of_forall fun d => hloc y y' hy' d
    · exact hint.const_mul _
    · exact Eventually.of_forall fun d => (hdc.comp (continuous_id.sub continuous_const)).continuousAt
  have hdiff : Differentiable ℝ (fun y => ∫ d, v (y - d) ∂μ) := fun y => (hderiv y).differentiableAt
  have hderiv_eq : deriv (fun y => ∫ d, v (y - d) ∂μ) = fun y => ∫ d, deriv v (y - d) ∂μ :=
    funext fun y => (hderiv y).deriv
  have hmono : Monotone (deriv v) := by
    have := hcv.monotoneOn_deriv (fun x _ => hd x)
    exact fun a b h => this (mem_univ a) (mem_univ b) h
  refine ⟨hI, hderiv, hcont, ?_, ?_, ?_, ?_⟩
  · apply Monotone.convexOn_univ_of_deriv hdiff
    rw [hderiv_eq]
    intro a b hab
    exact integral_mono (hI' a) (hI' b) fun d => hmono (by linarith)
  · exact contDiff_one_iff_deriv.mpr ⟨hdiff, by rw [hderiv_eq]; exact hcont⟩
  · exact fun y => integral_nonneg fun d => hnn _
  · refine ⟨K * ∫ d, (1 + |d|) ^ p ∂μ, mul_nonneg hK0 (integral_nonneg fun d => by positivity),
      fun y => ?_⟩
    calc ∫ d, v (y - d) ∂μ ≤ ∫ d, K * (1 + |y|) ^ p * (1 + |d|) ^ p ∂μ := by
          apply integral_mono (hI y) (hint.const_mul _)
          intro d
          calc v (y - d) ≤ K * (1 + |y - d|) ^ p := hK _
            _ ≤ K * ((1 + |y|) ^ p * (1 + |d|) ^ p) := by gcongr; exact pow_shift_le p y d
            _ = _ := by ring
      _ = _ := by rw [integral_const_mul]; ring

end InvCore
end

section  -- helper module InvMin
open Filter Topology Set

namespace InvMin

variable {J : ℝ → ℝ}

lemma least_min (hc : Continuous J) (ht : Tendsto J (cocompact ℝ) atTop) :
    IsLeast {y | ∀ z, J y ≤ J z} (sInf {y | ∀ z, J y ≤ J z}) := by
  obtain ⟨y0, hy0⟩ := hc.exists_forall_le ht
  have hne : ({y | ∀ z, J y ≤ J z} : Set ℝ).Nonempty := ⟨y0, hy0⟩
  have hcl : IsClosed {y | ∀ z, J y ≤ J z} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun z => isClosed_le hc continuous_const
  have hbdd : BddBelow {y | ∀ z, J y ≤ J z} := by
    have h := ht.eventually (eventually_gt_atTop (J y0))
    rw [Filter.Eventually, mem_cocompact] at h
    obtain ⟨K, hK, hKs⟩ := h
    obtain ⟨m, hm⟩ := hK.bddBelow
    refine ⟨m, fun y hy => ?_⟩
    by_cases hyK : y ∈ K
    · exact hm hyK
    · have := hKs hyK
      simp only [mem_setOf_eq] at this
      have := hy y0
      linarith
  exact ⟨hcl.csInf_mem hne hbdd, fun y hy => csInf_le hbdd hy⟩

variable (hd : Differentiable ℝ J) (hv : ConvexOn ℝ univ J) {a : ℝ}
  (ha : IsLeast {y | ∀ z, J y ≤ J z} a)
include hd hv ha

lemma deriv_mono : Monotone (deriv J) := fun x y h =>
  hv.monotoneOn_deriv (fun x _ => hd x) (mem_univ x) (mem_univ y) h

lemma deriv_at_min : deriv J a = 0 := by
  have : IsLocalMin J a := Filter.Eventually.of_forall fun z => ha.1 z
  exact this.deriv_eq_zero

lemma deriv_nonneg_of_ge {x : ℝ} (hx : a ≤ x) : 0 ≤ deriv J x := by
  rw [← deriv_at_min hd hv ha]; exact deriv_mono hd hv ha hx

lemma deriv_nonpos_of_le {x : ℝ} (hx : x ≤ a) : deriv J x ≤ 0 := by
  rw [← deriv_at_min hd hv ha]; exact deriv_mono hd hv ha hx

lemma deriv_neg_of_lt {x : ℝ} (hx : x < a) : deriv J x < 0 := by
  rcases (deriv_nonpos_of_le hd hv ha hx.le).lt_or_eq with h | h
  · exact h
  · exfalso
    have hmin : ∀ z, J x ≤ J z := by
      intro z
      rcases lt_trichotomy z x with hz | hz | hz
      · have := hv.slope_le_deriv (mem_univ z) (mem_univ x) hz (hd x)
        rw [h, slope_def_field] at this
        have : (J x - J z) / (x - z) * (x - z) ≤ 0 := by
          apply mul_nonpos_of_nonpos_of_nonneg this (by linarith)
        rw [div_mul_cancel₀ _ (by linarith)] at this
        linarith
      · rw [hz]
      · have := hv.deriv_le_slope (mem_univ x) (mem_univ z) hz (hd x)
        rw [h, slope_def_field] at this
        have : 0 ≤ (J z - J x) / (z - x) * (z - x) := mul_nonneg this (by linarith)
        rw [div_mul_cancel₀ _ (by linarith)] at this
        linarith
    have := ha.2 hmin
    linarith

lemma antitone_left : AntitoneOn J (Iic a) :=
  antitoneOn_of_deriv_nonpos (convex_Iic a) hd.continuous.continuousOn hd.differentiableOn
    fun x hx => deriv_nonpos_of_le hd hv ha (interior_subset hx : x ∈ Iic a)

lemma monotone_right : MonotoneOn J (Ici a) :=
  monotoneOn_of_deriv_nonneg (convex_Ici a) hd.continuous.continuousOn hd.differentiableOn
    fun x hx => deriv_nonneg_of_ge hd hv ha (interior_subset hx : x ∈ Ici a)

omit hd hv ha in
lemma bs_mem {b : ℝ} (hb : 0 < b) (x : ℝ) : max x (min a (x + b)) ∈ Icc x (x + b) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma bs_le {b : ℝ} (hb : 0 < b) (x : ℝ) : ∀ y ∈ Icc x (x + b), J (max x (min a (x + b))) ≤ J y := by
  intro y ⟨hy1, hy2⟩
  rcases le_or_gt a x with h1 | h1
  · rw [max_eq_left (min_le_left _ _ |>.trans h1)]
    exact monotone_right hd hv ha h1 (h1.trans hy1) hy1
  · rcases le_or_gt a (x + b) with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1.le]; exact ha.1 y
    · rw [min_eq_right h2.le, max_eq_right (by linarith)]
      exact antitone_left hd hv ha (hy2.trans h2.le) h2.le hy2

lemma sInf_eq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    sInf (J '' Icc x (x + b)) = J (max x (min a (x + b))) := by
  apply IsLeast.csInf_eq
  refine ⟨mem_image_of_mem _ (bs_mem (a := a) hb x), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact bs_le hd hv ha hb x y hy

omit hv ha in
lemma hasDerivAt_max_comp (h0 : deriv J a = 0) (x : ℝ) :
    HasDerivAt (fun x => J (max x a)) (deriv J (max x a)) x := by
  rcases lt_trichotomy x a with h | h | h
  · rw [max_eq_right h.le, h0]
    apply (hasDerivAt_const x (J a)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]
  · rw [h, max_self]
    have h1 : HasDerivWithinAt (fun y => J (max y a)) (deriv J a) (Ici a) a :=
      (hd a).hasDerivAt.hasDerivWithinAt.congr (fun y hy => by simp [max_eq_left (show a ≤ y from hy)])
        (by simp)
    have h2 : HasDerivWithinAt (fun y => J (max y a)) (deriv J a) (Iic a) a := by
      rw [h0]
      exact (hasDerivWithinAt_const a _ (J a)).congr
        (fun y hy => by simp [max_eq_right (show y ≤ a from hy)]) (by simp)
    have := h2.union h1
    rw [Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · rw [max_eq_left h.le]
    apply (hd x).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

omit hv ha in
lemma hasDerivAt_min_comp (h0 : deriv J a = 0) (x : ℝ) :
    HasDerivAt (fun x => J (min x a)) (deriv J (min x a)) x := by
  rcases lt_trichotomy x a with h | h | h
  · rw [min_eq_left h.le]
    apply (hd x).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [min_eq_left (le_of_lt hy)]
  · rw [h, min_self]
    have h1 : HasDerivWithinAt (fun y => J (min y a)) (deriv J a) (Iic a) a :=
      (hd a).hasDerivAt.hasDerivWithinAt.congr (fun y hy => by simp [min_eq_left (show y ≤ a from hy)])
        (by simp)
    have h2 : HasDerivWithinAt (fun y => J (min y a)) (deriv J a) (Ici a) a := by
      rw [h0]
      exact (hasDerivWithinAt_const a _ (J a)).congr
        (fun y hy => by simp [min_eq_right (show a ≤ y from hy)]) (by simp)
    have := h1.union h2
    rw [Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · rw [min_eq_right h.le, h0]
    apply (hasDerivAt_const x (J a)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [min_eq_right (le_of_lt hy)]

omit hd hv ha in
lemma bs_split {b : ℝ} (hb : 0 < b) (x : ℝ) :
    J (max x (min a (x + b))) = J (min (x + b) a) + J (max x a) - J a := by
  rcases le_or_gt (x + b) a with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith : x ≤ a), min_eq_right h1,
      max_eq_right (by linarith : x ≤ x + b)]; ring
  · rcases le_or_gt x a with h2 | h2
    · rw [min_eq_right h1.le, max_eq_right h2, min_eq_left h1.le, max_eq_right h2]; ring
    · rw [min_eq_right h1.le, max_eq_left h2.le, min_eq_left h1.le, max_eq_left (by linarith)]
      ring

lemma bs_hasDerivAt {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun x => J (max x (min a (x + b)))) (deriv J (max x (min a (x + b)))) x := by
  have h0 := deriv_at_min hd hv ha
  have e : (fun x => J (max x (min a (x + b)))) =
      fun x => J (min (x + b) a) + J (max x a) - J a := funext (bs_split hb)
  rw [e]
  have h1 := (hasDerivAt_min_comp hd h0 (x + b)).comp_add_const x b
  have h2 := hasDerivAt_max_comp hd h0 x
  have h3 := (h1.add h2).sub_const (J a)
  have hval : deriv J (min (x + b) a) + deriv J (max x a) = deriv J (max x (min a (x + b))) := by
    rcases le_or_gt (x + b) a with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith : x ≤ a), h0, min_eq_right h1,
        max_eq_right (by linarith : x ≤ x + b)]; ring
    · rcases le_or_gt x a with h2 | h2
      · rw [min_eq_right h1.le, max_eq_right h2, min_eq_left h1.le, max_eq_right h2, h0]; ring
      · rw [min_eq_right h1.le, max_eq_left h2.le, min_eq_left h1.le, max_eq_left (by linarith), h0]
        ring
  exact h3.congr_deriv hval

/-- Properties of `I x = J (δ(x))`. -/
lemma bs_props {b : ℝ} (hb : 0 < b) (hcd : ContDiff ℝ 1 J) :
    ContDiff ℝ 1 (fun x => J (max x (min a (x + b)))) ∧
    ConvexOn ℝ univ (fun x => J (max x (min a (x + b)))) ∧
    deriv (fun x => J (max x (min a (x + b)))) = fun x => deriv J (max x (min a (x + b))) := by
  have hder := bs_hasDerivAt hd hv ha hb
  have heq : deriv (fun x => J (max x (min a (x + b)))) = fun x => deriv J (max x (min a (x + b))) :=
    funext fun x => (hder x).deriv
  have hdiff : Differentiable ℝ (fun x => J (max x (min a (x + b)))) := fun x => (hder x).differentiableAt
  have hbsmono : Monotone (fun x : ℝ => max x (min a (x + b))) := by
    intro x y hxy
    exact max_le_max hxy (min_le_min_left _ (by linarith))
  refine ⟨contDiff_one_iff_deriv.mpr ⟨hdiff, ?_⟩, ?_, heq⟩
  · rw [heq]
    exact (contDiff_one_iff_deriv.mp hcd).2.comp (by fun_prop)
  · apply Monotone.convexOn_univ_of_deriv hdiff
    rw [heq]
    exact fun x y h => deriv_mono hd hv ha (hbsmono h)

end InvMin
end

section  -- helper module InvStep
open MeasureTheory Filter Topology Set InvCore

namespace CapacitatedInventory.Discounted.InvStep

lemma G_bound (M : Data) (hM : M.Standing) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y, M.G y ≤ A * (1 + |y|) ^ M.p := by
  obtain ⟨C, hC⟩ := hM.G_growth.bound
  rw [Filter.Eventually, mem_cocompact] at hC
  obtain ⟨K, hK, hKs⟩ := hC
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hM.G_contDiff.continuous.continuousOn
  refine ⟨|B| + |C|, by positivity, fun y => ?_⟩
  have h1p : 1 ≤ (1 + |y|) ^ M.p := one_le_pow₀ (by linarith [abs_nonneg y])
  have hyp : |y| ^ M.p ≤ (1 + |y|) ^ M.p := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  by_cases hy : y ∈ K
  · have := hB y hy
    have h1 : M.G y ≤ ‖M.G y‖ := le_abs_self _
    have : B ≤ |B| := le_abs_self _
    nlinarith [abs_nonneg C, abs_nonneg B]
  · have := hKs hy
    simp only [Set.mem_setOf_eq, Real.norm_eq_abs, abs_pow, abs_abs] at this
    have h1 : M.G y ≤ |M.G y| := le_abs_self _
    have : C ≤ |C| := le_abs_self _
    nlinarith [abs_nonneg C, abs_nonneg B, mul_le_mul_of_nonneg_left hyp (abs_nonneg C),
      mul_le_mul_of_nonneg_right this (pow_nonneg (abs_nonneg y) M.p),
      mul_nonneg (abs_nonneg B) (zero_le_one.trans h1p)]

lemma hint (M : Data) (hM : M.Standing) : Integrable (fun d : ℝ => (1 + |d|) ^ M.p) M.μ := by
  haveI := hM.μ_prob
  have hm : Integrable (fun d : ℝ => |d| ^ M.p) M.μ := by
    have := (hM.moments M.p le_rfl).abs
    simpa [abs_pow] using this
  refine Integrable.mono' ((hm.add (integrable_const 1)).const_mul (2 ^ M.p)) (by fun_prop) ?_
  refine Eventually.of_forall fun d => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have ht := abs_nonneg d
  rcases le_total |d| 1 with h | h
  · calc (1 + |d|) ^ M.p ≤ 2 ^ M.p := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ 2 ^ M.p * (|d| ^ M.p + 1) := by
        have : 0 ≤ |d| ^ M.p := by positivity
        nlinarith [pow_pos (two_pos (α := ℝ)) M.p]
  · calc (1 + |d|) ^ M.p ≤ (2 * |d|) ^ M.p := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2 ^ M.p * |d| ^ M.p := mul_pow _ _ _
      _ ≤ 2 ^ M.p * (|d| ^ M.p + 1) := by nlinarith [pow_pos (two_pos (α := ℝ)) M.p]

lemma G_nice (M : Data) (hM : M.Standing) : Nice M.p M.G := by
  obtain ⟨A, hA0, hA⟩ := G_bound M hM
  exact ⟨hM.G_convex, hM.G_contDiff, hM.G_nonneg, A, hA0, hA⟩

/-- One step of the dynamic program. -/
structure StepFacts (M : Data) (b : ℝ) (n : ℕ) : Prop where
  J_cd : ContDiff ℝ 1 (J M b (n + 1))
  J_cvx : ConvexOn ℝ univ (J M b (n + 1))
  J_least : IsLeast (minimizers (J M b (n + 1))) (yStar M b (n + 1))
  J_deriv : ∀ y, deriv (J M b (n + 1)) y =
    M.c + deriv M.G y + M.α * ∫ d, deriv (value M b n) (y - d) ∂M.μ
  I_eq : ∀ x, I M b (n + 1) x = J M b (n + 1) (baseStock b (yStar M b (n + 1)) x)
  I_cd : ContDiff ℝ 1 (I M b (n + 1))
  I_cvx : ConvexOn ℝ univ (I M b (n + 1))
  I_deriv : ∀ x, deriv (I M b (n + 1)) x =
    deriv (J M b (n + 1)) (baseStock b (yStar M b (n + 1)) x)
  v_nice : Nice M.p (value M b (n + 1))

lemma step (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (n : ℕ)
    (hv : Nice M.p (value M b n)) : StepFacts M b n := by
  haveI := hM.μ_prob
  obtain ⟨hEi, hEd, hEc, hEn⟩ := expect_nice (μ := M.μ) hv (hint M hM)
  set E := fun y => ∫ d, value M b n (y - d) ∂M.μ with hE
  have hJeq : J M b (n + 1) = fun y => M.c * y + M.G y + M.α * E y := rfl
  have hGd : Differentiable ℝ M.G := hM.G_contDiff.differentiable one_ne_zero
  have hJder : ∀ y, HasDerivAt (J M b (n + 1))
      (M.c + deriv M.G y + M.α * ∫ d, deriv (value M b n) (y - d) ∂M.μ) y := by
    intro y
    rw [hJeq]
    have h1 : HasDerivAt (fun y => M.c * y) M.c y := by simpa using (hasDerivAt_id' y).const_mul M.c
    have h2 : HasDerivAt (fun y => M.G y) (deriv M.G y) y := (hGd y).hasDerivAt
    have h3 : HasDerivAt (fun y => M.α * E y) (M.α * ∫ d, deriv (value M b n) (y - d) ∂M.μ) y :=
      (hEd y).const_mul M.α
    exact (h1.add h2).add h3
  have hJd : Differentiable ℝ (J M b (n + 1)) := fun y => (hJder y).differentiableAt
  have hJderiv : ∀ y, deriv (J M b (n + 1)) y =
      M.c + deriv M.G y + M.α * ∫ d, deriv (value M b n) (y - d) ∂M.μ := fun y => (hJder y).deriv
  have hJcd : ContDiff ℝ 1 (J M b (n + 1)) := by
    refine contDiff_one_iff_deriv.mpr ⟨hJd, ?_⟩
    rw [funext hJderiv]
    exact (continuous_const.add (contDiff_one_iff_deriv.mp hM.G_contDiff).2).add
      (continuous_const.mul hEc)
  have hα0 : 0 ≤ M.α := hM.α_pos.le
  have hJcvx : ConvexOn ℝ univ (J M b (n + 1)) := by
    rw [hJeq]
    have h1 : ConvexOn ℝ univ (fun y : ℝ => M.c * y) := (convexOn_id convex_univ).smul hM.c_nonneg
      |>.congr (fun y _ => by simp [smul_eq_mul])
    have h2 := hEn.1.smul hα0
    exact (h1.add hM.G_convex).add (h2.congr fun y _ => by simp [smul_eq_mul])
  have hJge : ∀ y, M.c * y + M.G y ≤ J M b (n + 1) y := fun y => by
    rw [hJeq]; simp only; nlinarith [hEn.2.2.1 y]
  have hJt : Tendsto (J M b (n + 1)) (cocompact ℝ) atTop :=
    tendsto_atTop_mono hJge hM.cG_tendsto
  have hleast := InvMin.least_min hJcd.continuous hJt
  set a := yStar M b (n + 1) with ha
  have hleast' : IsLeast {y | ∀ z, J M b (n + 1) y ≤ J M b (n + 1) z} a := hleast
  have hIeq : ∀ x, I M b (n + 1) x = J M b (n + 1) (baseStock b a x) := fun x =>
    InvMin.sInf_eq hJd hJcvx hleast' hb x
  have hIfun : I M b (n + 1) = fun x => J M b (n + 1) (max x (min a (x + b))) := funext hIeq
  obtain ⟨hIcd, hIcvx, hIder⟩ := InvMin.bs_props hJd hJcvx hleast' hb hJcd
  have hveq : value M b (n + 1) = fun x => -M.c * x + I M b (n + 1) x := rfl
  refine ⟨hJcd, hJcvx, hleast, hJderiv, hIeq, hIfun ▸ hIcd, hIfun ▸ hIcvx,
    fun x => by rw [hIfun, hIder]; rfl, ?_⟩
  -- niceness of value (n+1)
  obtain ⟨A, hA0, hA⟩ := G_bound M hM
  obtain ⟨KE, hKE0, hKE⟩ := hEn.2.2.2
  refine ⟨?_, ?_, ?_, A + M.α * KE, by positivity, ?_⟩
  · rw [hveq, hIfun]
    have h1 : ConvexOn ℝ univ (fun y : ℝ => -M.c * y) :=
      (LinearMap.mul ℝ ℝ (-M.c)).convexOn convex_univ |>.congr fun y _ => by simp
    exact h1.add hIcvx
  · rw [hveq, hIfun]
    exact (contDiff_const.mul contDiff_id).add hIcd
  · intro x
    rw [hveq]; dsimp only; rw [hIeq]
    have hm := InvMin.bs_mem (a := a) hb x
    have := hJge (baseStock b a x)
    have := hM.G_nonneg (baseStock b a x)
    have : M.c * x ≤ M.c * baseStock b a x := mul_le_mul_of_nonneg_left hm.1 hM.c_nonneg
    linarith
  · intro x
    rw [hveq]; dsimp only; rw [hIeq]
    have hle := InvMin.bs_le hJd hJcvx hleast' hb x x ⟨le_rfl, by linarith⟩
    have : J M b (n + 1) x = M.c * x + M.G x + M.α * E x := rfl
    have := hA x
    have := mul_le_mul_of_nonneg_left (hKE x) hα0
    simp only [baseStock] at *
    nlinarith

end CapacitatedInventory.Discounted.InvStep
end

section  -- helper module InvT2
open MeasureTheory Filter Topology Set InvCore

namespace CapacitatedInventory.Discounted.InvStep

lemma value_zero_nice (M : Data) (b : ℝ) : Nice M.p (value M b 0) := by
  have h : value M b 0 = fun _ => 0 := rfl
  rw [h]
  exact ⟨convexOn_const 0 convex_univ, contDiff_const, fun _ => le_rfl, 0, le_rfl, fun x => by simp⟩

lemma value_nice (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    ∀ n, Nice M.p (value M b n)
  | 0 => value_zero_nice M b
  | n + 1 => (step M hM b hb n (value_nice M hM b hb n)).v_nice

lemma facts (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (n : ℕ) : StepFacts M b n :=
  step M hM b hb n (value_nice M hM b hb n)

lemma integrable_value (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (n : ℕ) (y : ℝ) :
    Integrable (fun d => value M b n (y - d)) M.μ := by
  haveI := hM.μ_prob
  exact (expect_nice (μ := M.μ) (value_nice M hM b hb n) (hint M hM)).1 y

lemma value_mono (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    ∀ n x, value M b n x ≤ value M b (n + 1) x
  | 0, x => (value_nice M hM b hb 1).2.2.1 x
  | n + 1, x => by
    have ih := value_mono M hM b hb n
    have hJ : ∀ y, J M b (n + 1) y ≤ J M b (n + 2) y := by
      intro y
      have : ∫ d, value M b n (y - d) ∂M.μ ≤ ∫ d, value M b (n + 1) (y - d) ∂M.μ :=
        integral_mono (integrable_value M hM b hb n y) (integrable_value M hM b hb (n + 1) y)
          fun d => ih (y - d)
      show M.c * y + M.G y + M.α * _ ≤ M.c * y + M.G y + M.α * _
      have := mul_le_mul_of_nonneg_left this hM.α_pos.le
      linarith
    show -M.c * x + I M b (n + 1) x ≤ -M.c * x + I M b (n + 2) x
    rw [(facts M hM b hb n).I_eq, (facts M hM b hb (n + 1)).I_eq]
    have hle := InvMin.bs_le ((facts M hM b hb n).J_cd.differentiable one_ne_zero)
      (facts M hM b hb n).J_cvx (facts M hM b hb n).J_least hb x
      (baseStock b (yStar M b (n + 2)) x) (InvMin.bs_mem hb x)
    have := hJ (baseStock b (yStar M b (n + 2)) x)
    unfold baseStock at *
    linarith

end CapacitatedInventory.Discounted.InvStep

namespace CapacitatedInventory.Discounted.InvStep

lemma deriv_value_succ (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (k : ℕ) (z : ℝ) :
    deriv (value M b (k + 1)) z = -M.c + deriv (I M b (k + 1)) z := by
  have hI := ((facts M hM b hb k).I_cd.differentiable one_ne_zero) z
  have h : HasDerivAt (value M b (k + 1)) (-M.c + deriv (I M b (k + 1)) z) z := by
    have h1 : HasDerivAt (fun x => -M.c * x) (-M.c) z := by
      simpa using (hasDerivAt_id' z).const_mul (-M.c)
    exact h1.add hI.hasDerivAt
  exact h.deriv

lemma deriv_value_zero (M : Data) (b : ℝ) (z : ℝ) : deriv (value M b 0) z = 0 := by
  have h : value M b 0 = fun _ => 0 := rfl
  rw [h]; simp

lemma deriv_I_zero (M : Data) (b : ℝ) (z : ℝ) : deriv (I M b 0) z = 0 := by
  have h : I M b 0 = fun _ => 0 := rfl
  rw [h]; simp

lemma integrable_deriv (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (n : ℕ) (y : ℝ) :
    Integrable (fun d => deriv (value M b n) (y - d)) M.μ := by
  haveI := hM.μ_prob
  obtain ⟨K, hK0, hK⟩ := deriv_bound (value_nice M hM b hb n)
  exact integrable_shift (contDiff_one_iff_deriv.mp (value_nice M hM b hb n).2.1).2 hK
    (hint M hM) y

end CapacitatedInventory.Discounted.InvStep

namespace CapacitatedInventory.Discounted.InvStep

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

lemma e_of_d (m : ℕ)
    (hd : ∀ x, x ≤ yStar M b (m + 1) → deriv (I M b (m + 1)) x ≤ deriv (I M b m) x) :
    ∀ x, x ≤ yStar M b (m + 1) → deriv (J M b (m + 2)) x ≤ deriv (J M b (m + 1)) x := by
  have hv : ∀ z, z ≤ yStar M b (m + 1) →
      deriv (value M b (m + 1)) z ≤ deriv (value M b m) z := by
    intro z hz
    cases m with
    | zero =>
      rw [deriv_value_succ M hM b hb, deriv_value_zero]
      have := hd z hz
      rw [deriv_I_zero] at this
      linarith [hM.c_nonneg]
    | succ k =>
      rw [deriv_value_succ M hM b hb, deriv_value_succ M hM b hb]
      linarith [hd z hz]
  intro x hx
  rw [(facts M hM b hb (m + 1)).J_deriv, (facts M hM b hb m).J_deriv]
  have hae : ∀ᵐ d ∂M.μ, 0 ≤ d := by
    rw [ae_iff]
    have : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hM.demand_nonneg
  have : ∫ d, deriv (value M b (m + 1)) (x - d) ∂M.μ ≤ ∫ d, deriv (value M b m) (x - d) ∂M.μ := by
    apply integral_mono_ae (integrable_deriv M hM b hb _ x) (integrable_deriv M hM b hb _ x)
    filter_upwards [hae] with d hd0
    exact hv _ (by linarith)
  have := mul_le_mul_of_nonneg_left this hM.α_pos.le
  linarith

lemma f_of_e (m : ℕ)
    (he : ∀ x, x ≤ yStar M b (m + 1) → deriv (J M b (m + 2)) x ≤ deriv (J M b (m + 1)) x) :
    yStar M b (m + 1) ≤ yStar M b (m + 2) := by
  by_contra h
  push_neg at h
  have F := facts M hM b hb m
  have F' := facts M hM b hb (m + 1)
  have h1 := InvMin.deriv_neg_of_lt (F.J_cd.differentiable one_ne_zero) F.J_cvx F.J_least h
  have h2 := InvMin.deriv_at_min (F'.J_cd.differentiable one_ne_zero) F'.J_cvx F'.J_least
  have := he _ h.le
  linarith

lemma d_zero : ∀ x, x ≤ yStar M b 1 → deriv (I M b 1) x ≤ deriv (I M b 0) x := by
  intro x hx
  have F := facts M hM b hb 0
  rw [F.I_deriv, deriv_I_zero]
  apply InvMin.deriv_nonpos_of_le (F.J_cd.differentiable one_ne_zero) F.J_cvx F.J_least
  exact max_le hx (min_le_left _ _)

lemma d_succ (m : ℕ)
    (he : ∀ x, x ≤ yStar M b (m + 1) → deriv (J M b (m + 2)) x ≤ deriv (J M b (m + 1)) x)
    (hf : yStar M b (m + 1) ≤ yStar M b (m + 2)) :
    ∀ x, x ≤ yStar M b (m + 2) → deriv (I M b (m + 2)) x ≤ deriv (I M b (m + 1)) x := by
  intro x hx
  have F := facts M hM b hb m
  have F' := facts M hM b hb (m + 1)
  have Fd := F.J_cd.differentiable one_ne_zero
  have Fd' := F'.J_cd.differentiable one_ne_zero
  rw [F'.I_deriv, F.I_deriv]
  unfold baseStock
  set A := yStar M b (m + 2)
  set a := yStar M b (m + 1)
  rcases le_or_gt A (x + b) with h1 | h1
  · rw [min_eq_left h1, max_eq_right hx, InvMin.deriv_at_min Fd' F'.J_cvx F'.J_least,
      min_eq_left (hf.trans h1)]
    exact InvMin.deriv_nonneg_of_ge Fd F.J_cvx F.J_least (le_max_right _ _)
  · rw [min_eq_right h1.le, max_eq_right (by linarith)]
    rcases le_or_gt (x + b) a with h2 | h2
    · rw [min_eq_right h2, max_eq_right (by linarith)]
      exact he _ h2
    · rw [min_eq_left h2.le]
      have := InvMin.deriv_nonneg_of_ge Fd F.J_cvx F.J_least (le_max_right x a)
      have := InvMin.deriv_nonpos_of_le Fd' F'.J_cvx F'.J_least h1.le
      linarith

lemma def_all : ∀ m : ℕ,
    (∀ x, x ≤ yStar M b (m + 1) → deriv (I M b (m + 1)) x ≤ deriv (I M b m) x) ∧
    (∀ x, x ≤ yStar M b (m + 1) → deriv (J M b (m + 2)) x ≤ deriv (J M b (m + 1)) x) ∧
    yStar M b (m + 1) ≤ yStar M b (m + 2)
  | 0 => by
    have hd := d_zero M hM b hb
    have he := e_of_d M hM b hb 0 hd
    exact ⟨hd, he, f_of_e M hM b hb 0 he⟩
  | m + 1 => by
    obtain ⟨_, he, hf⟩ := def_all m
    have hd := d_succ M hM b hb m he hf
    have he' := e_of_d M hM b hb (m + 1) hd
    exact ⟨hd, he', f_of_e M hM b hb (m + 1) he'⟩

end CapacitatedInventory.Discounted.InvStep
end

section  -- helper module InvT3
open MeasureTheory Set
open CapacitatedInventory.Discounted CapacitatedInventory.Discounted.InvStep

namespace CapacitatedInventory.Discounted.T3

variable (M : Data) (hM : M.Standing) (b₁ b₂ : ℝ) (hb₁ : 0 < b₁) (h₁₂ : b₁ < b₂)
include hM hb₁ h₁₂

lemma ystar_of_deriv (n : ℕ)
    (H : ∀ x, deriv (J M b₁ (n + 1)) x ≤ deriv (J M b₂ (n + 1)) x) :
    yStar M b₂ (n + 1) ≤ yStar M b₁ (n + 1) := by
  have hb₂ : 0 < b₂ := hb₁.trans h₁₂
  by_contra h
  push_neg at h
  have F1 := facts M hM b₁ hb₁ n
  have F2 := facts M hM b₂ hb₂ n
  have h1 := InvMin.deriv_neg_of_lt (F2.J_cd.differentiable one_ne_zero) F2.J_cvx F2.J_least h
  have h2 := InvMin.deriv_at_min (F1.J_cd.differentiable one_ne_zero) F1.J_cvx F1.J_least
  have := H (yStar M b₁ (n + 1))
  linarith

lemma deriv_cmp : ∀ n : ℕ, ∀ x, deriv (J M b₁ (n + 1)) x ≤ deriv (J M b₂ (n + 1)) x
  | 0, x => by
    have hb₂ : 0 < b₂ := hb₁.trans h₁₂
    rw [(facts M hM b₁ hb₁ 0).J_deriv, (facts M hM b₂ hb₂ 0).J_deriv]
    simp [deriv_value_zero]
  | n + 1, x => by
    have hb₂ : 0 < b₂ := hb₁.trans h₁₂
    have H := deriv_cmp n
    have hy := ystar_of_deriv M hM b₁ b₂ hb₁ h₁₂ n H
    have F1 := facts M hM b₁ hb₁ n
    have F2 := facts M hM b₂ hb₂ n
    have d1 := F1.J_cd.differentiable one_ne_zero
    have d2 := F2.J_cd.differentiable one_ne_zero
    -- compare I'
    have hI : ∀ z, deriv (I M b₁ (n + 1)) z ≤ deriv (I M b₂ (n + 1)) z := by
      intro z
      rw [F1.I_deriv, F2.I_deriv]
      unfold baseStock
      set y1 := yStar M b₁ (n + 1)
      set y2 := yStar M b₂ (n + 1)
      rcases le_or_gt y1 z with c1 | c1
      · rw [max_eq_left ((min_le_left _ _).trans c1), max_eq_left ((min_le_left _ _).trans (hy.trans c1))]
        exact H z
      · have hl : deriv (J M b₁ (n + 1)) (max z (min y1 (z + b₁))) ≤ 0 :=
          InvMin.deriv_nonpos_of_le d1 F1.J_cvx F1.J_least (max_le c1.le (min_le_left _ _))
        rcases le_or_gt y2 z with c2 | c2
        · rw [max_eq_left ((min_le_left _ _).trans c2)]
          have := InvMin.deriv_nonneg_of_ge d2 F2.J_cvx F2.J_least c2
          linarith
        · rcases le_or_gt y2 (z + b₂) with c3 | c3
          · rw [min_eq_left c3, max_eq_right c2.le, InvMin.deriv_at_min d2 F2.J_cvx F2.J_least]
            exact hl
          · rw [min_eq_right (by linarith : z + b₁ ≤ y1), max_eq_right (show z ≤ z + b₁ by linarith),
              min_eq_right c3.le, max_eq_right (show z ≤ z + b₂ by linarith)]
            calc deriv (J M b₁ (n + 1)) (z + b₁) ≤ deriv (J M b₁ (n + 1)) (z + b₂) :=
                  InvMin.deriv_mono d1 F1.J_cvx F1.J_least (by linarith)
              _ ≤ _ := H _
    rw [(facts M hM b₁ hb₁ (n + 1)).J_deriv, (facts M hM b₂ hb₂ (n + 1)).J_deriv]
    have : ∫ d, deriv (value M b₁ (n + 1)) (x - d) ∂M.μ ≤
        ∫ d, deriv (value M b₂ (n + 1)) (x - d) ∂M.μ := by
      apply integral_mono (integrable_deriv M hM b₁ hb₁ _ x) (integrable_deriv M hM b₂ hb₂ _ x)
      intro d
      simp only
      rw [deriv_value_succ M hM b₁ hb₁, deriv_value_succ M hM b₂ hb₂]
      linarith [hI (x - d)]
    have := mul_le_mul_of_nonneg_left this hM.α_pos.le
    linarith

lemma value_cmp : ∀ n : ℕ, ∀ x, value M b₂ n x ≤ value M b₁ n x
  | 0, x => le_rfl
  | n + 1, x => by
    have hb₂ : 0 < b₂ := hb₁.trans h₁₂
    have ih := value_cmp n
    have hJ : ∀ y, J M b₂ (n + 1) y ≤ J M b₁ (n + 1) y := by
      intro y
      have : ∫ d, value M b₂ n (y - d) ∂M.μ ≤ ∫ d, value M b₁ n (y - d) ∂M.μ :=
        integral_mono (integrable_value M hM b₂ hb₂ n y) (integrable_value M hM b₁ hb₁ n y)
          fun d => ih (y - d)
      show M.c * y + M.G y + M.α * _ ≤ M.c * y + M.G y + M.α * _
      have := mul_le_mul_of_nonneg_left this hM.α_pos.le
      linarith
    have F1 := facts M hM b₁ hb₁ n
    have F2 := facts M hM b₂ hb₂ n
    show -M.c * x + I M b₂ (n + 1) x ≤ -M.c * x + I M b₁ (n + 1) x
    rw [F1.I_eq, F2.I_eq]
    have hm := InvMin.bs_mem (a := yStar M b₁ (n + 1)) hb₁ x
    have hle := InvMin.bs_le (F2.J_cd.differentiable one_ne_zero) F2.J_cvx F2.J_least hb₂ x
      (baseStock b₁ (yStar M b₁ (n + 1)) x) ⟨hm.1, hm.2.trans (by linarith)⟩
    have := hJ (baseStock b₁ (yStar M b₁ (n + 1)) x)
    unfold baseStock at *
    linarith

end CapacitatedInventory.Discounted.T3
end

section  -- helper module InvT4
open MeasureTheory Filter Topology Set InvCore

namespace CapacitatedInventory.Discounted.InvStep

lemma bern (s : ℝ) (hs : 0 ≤ s) : ∀ n : ℕ, (1 + s) ^ (n + 1) ≤ 1 + (n + 1) * s * (1 + s) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bern s hs n
    have h1 : 1 ≤ (1 + s) ^ (n + 1) := one_le_pow₀ (by linarith)
    have e : (1 + s) ^ (n + 1 + 1) = (1 + s) ^ (n + 1) * (1 + s) := pow_succ _ _
    have e2 : (1 + s) ^ (n + 1) = (1 + s) ^ n * (1 + s) := pow_succ _ _
    rw [e]
    push_cast
    calc (1 + s) ^ (n + 1) * (1 + s) ≤ (1 + (n + 1) * s * (1 + s) ^ n) * (1 + s) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + s + (n + 1) * s * ((1 + s) ^ n * (1 + s)) := by ring
      _ = 1 + s + (n + 1) * s * (1 + s) ^ (n + 1) := by rw [← e2]
      _ ≤ 1 + (n + 1 + 1) * s * (1 + s) ^ (n + 1) := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hs]

lemma key (t L : ℝ) (ht : 0 ≤ t) (hL : 1 ≤ L) (n : ℕ) :
    (1 + t / L) ^ (n + 1) ≤ 1 + ((n + 1) / L) * (1 + t) ^ (n + 1) := by
  have hL0 : 0 < L := by linarith
  have hs : 0 ≤ t / L := div_nonneg ht hL0.le
  have hst : t / L ≤ t := div_le_self ht hL
  have h1 := bern (t / L) hs n
  have h2 : (1 + t / L) ^ n ≤ (1 + t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 : t * (1 + t) ^ n ≤ (1 + t) ^ (n + 1) := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + t) n]
  calc (1 + t / L) ^ (n + 1) ≤ 1 + (n + 1) * (t / L) * (1 + t / L) ^ n := h1
    _ ≤ 1 + (n + 1) * (t / L) * (1 + t) ^ n := by gcongr
    _ = 1 + ((n + 1) / L) * (t * (1 + t) ^ n) := by ring
    _ ≤ 1 + ((n + 1) / L) * (1 + t) ^ (n + 1) := by gcongr

lemma value_le_one_step (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) (n : ℕ) (x : ℝ) :
    value M b (n + 1) x ≤ M.G x + M.α * ∫ d, value M b n (x - d) ∂M.μ := by
  have F := facts M hM b hb n
  show -M.c * x + I M b (n + 1) x ≤ _
  rw [F.I_eq]
  have := InvMin.bs_le (F.J_cd.differentiable one_ne_zero) F.J_cvx F.J_least hb x x
    ⟨le_rfl, by linarith⟩
  have e : J M b (n + 1) x = M.c * x + M.G x + M.α * ∫ d, value M b n (x - d) ∂M.μ := rfl
  unfold baseStock
  linarith

/-- Uniform polynomial bound on all `v_n`. -/
lemma value_uniform (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    ∃ K L : ℝ, 0 ≤ K ∧ 1 ≤ L ∧ ∀ n x, value M b n x ≤ K * (L + |x|) ^ M.p := by
  haveI := hM.μ_prob
  obtain ⟨A, hA0, hA⟩ := G_bound M hM
  obtain ⟨q, hq⟩ : ∃ q, M.p = q + 1 := ⟨M.p - 1, by have := hM.p_pos; omega⟩
  set M1 := ∫ d, (1 + |d|) ^ M.p ∂M.μ
  have hM1 : 0 ≤ M1 := integral_nonneg fun _ => by positivity
  have hα0 := hM.α_pos
  have hα1 := hM.α_lt_one
  set L := max 1 (2 * M.α * (q + 1) * M1 / (1 - M.α)) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  set lam := 1 + ((q + 1) / L) * M1 with hlam
  have hαlam : M.α * lam ≤ (1 + M.α) / 2 := by
    have h1 : 2 * M.α * (q + 1) * M1 / (1 - M.α) ≤ L := le_max_right _ _
    have h2 : 2 * M.α * (q + 1) * M1 ≤ L * (1 - M.α) := by
      rw [div_le_iff₀ (by linarith)] at h1; linarith
    have h3 : M.α * ((q + 1) / L * M1) ≤ (1 - M.α) / 2 := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hL0 (by norm_num)]
      nlinarith
    rw [hlam]; nlinarith
  set K := A / (1 - M.α * lam) * 1 with hK
  have hden : 0 < 1 - M.α * lam := by linarith
  have hK0 : 0 ≤ K := by positivity
  have hKeq : A + M.α * lam * K ≤ K := by
    rw [hK, mul_one]
    have : A / (1 - M.α * lam) * (1 - M.α * lam) = A := div_mul_cancel₀ _ hden.ne'
    nlinarith
  refine ⟨K, L, hK0, hL1, fun n => ?_⟩
  induction n with
  | zero => intro x; show (0:ℝ) ≤ _; positivity
  | succ n ih =>
    intro x
    have hae : ∀ᵐ d ∂M.μ, 0 ≤ d := by
      rw [ae_iff]
      have : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext; simp
      rw [this]; exact hM.demand_nonneg
    have hX : 0 < L + |x| := by positivity
    have hint1 := hint M hM
    have hbd : ∀ᵐ d ∂M.μ, value M b n (x - d) ≤
        K * (L + |x|) ^ M.p * (1 + ((q + 1) / L) * (1 + |d|) ^ M.p) := by
      filter_upwards [hae] with d hd
      have e1 : L + |x - d| ≤ (L + |x|) * (1 + d / L) := by
        have := abs_sub x d
        rw [abs_of_nonneg hd] at this
        have : (L + |x|) * (1 + d / L) = L + |x| + d + |x| * d / L := by field_simp; ring
        rw [this]
        have : 0 ≤ |x| * d / L := by positivity
        linarith
      have e2 : (1 + d / L) ^ M.p ≤ 1 + ((q + 1) / L) * (1 + |d|) ^ M.p := by
        rw [hq, abs_of_nonneg hd]; exact key d L hd hL1 q
      calc value M b n (x - d) ≤ K * (L + |x - d|) ^ M.p := ih _
        _ ≤ K * ((L + |x|) * (1 + d / L)) ^ M.p := by gcongr
        _ = K * (L + |x|) ^ M.p * (1 + d / L) ^ M.p := by rw [mul_pow]; ring
        _ ≤ _ := by gcongr
    have hI : ∫ d, value M b n (x - d) ∂M.μ ≤ K * (L + |x|) ^ M.p * lam := by
      calc ∫ d, value M b n (x - d) ∂M.μ ≤
          ∫ d, K * (L + |x|) ^ M.p * (1 + ((q + 1) / L) * (1 + |d|) ^ M.p) ∂M.μ :=
            integral_mono_ae (integrable_value M hM b hb n x)
              (((integrable_const 1).add (hint1.const_mul _)).const_mul _) hbd
        _ = K * (L + |x|) ^ M.p * lam := by
            rw [integral_const_mul, integral_add (integrable_const 1) (hint1.const_mul _),
              integral_const_mul]
            simp only [integral_const, smul_eq_mul, hlam, probReal_univ, mul_one]; rfl
    have hG : M.G x ≤ A * (L + |x|) ^ M.p := by
      calc M.G x ≤ A * (1 + |x|) ^ M.p := hA x
        _ ≤ A * (L + |x|) ^ M.p := by gcongr
    have h1 := value_le_one_step M hM b hb n x
    have hP : 0 ≤ (L + |x|) ^ M.p := by positivity
    have := mul_le_mul_of_nonneg_left hI hα0.le
    nlinarith [mul_le_mul_of_nonneg_right hKeq hP]

end CapacitatedInventory.Discounted.InvStep
end

section  -- helper module InvT4b
open MeasureTheory Filter Topology Set InvCore

namespace CapacitatedInventory.Discounted.InvStep

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

lemma value_monotone (x : ℝ) : Monotone (fun n => value M b n x) :=
  monotone_nat_of_le_succ fun n => value_mono M hM b hb n x

lemma value_bdd (x : ℝ) : BddAbove (range fun n => value M b n x) := by
  obtain ⟨K, L, hK, hL, h⟩ := value_uniform M hM b hb
  exact ⟨K * (L + |x|) ^ M.p, by rintro _ ⟨n, rfl⟩; exact h n x⟩

lemma vInf_tendsto (x : ℝ) : Tendsto (fun n => value M b n x) atTop (𝓝 (vInf M b x)) :=
  tendsto_atTop_ciSup (value_monotone M hM b hb x) (value_bdd M hM b hb x)

lemma value_le_vInf (n : ℕ) (x : ℝ) : value M b n x ≤ vInf M b x :=
  le_ciSup (value_bdd M hM b hb x) n

lemma vInf_nonneg (x : ℝ) : 0 ≤ vInf M b x :=
  ((value_nice M hM b hb 0).2.2.1 x).trans (value_le_vInf M hM b hb 0 x)

lemma vInf_convex : ConvexOn ℝ univ (vInf M b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have h1 := vInf_tendsto M hM b hb (s • x + t • y)
  have h2 := ((vInf_tendsto M hM b hb x).const_smul s).add ((vInf_tendsto M hM b hb y).const_smul t)
  exact le_of_tendsto_of_tendsto' h1 h2 fun n =>
    (value_nice M hM b hb n).1.2 (mem_univ x) (mem_univ y) hs ht hst

lemma vInf_cont : Continuous (vInf M b) := by
  have := (vInf_convex M hM b hb).continuousOn isOpen_univ
  exact continuousOn_univ.mp this

lemma vInf_uniform : ∃ K L : ℝ, 0 ≤ K ∧ 1 ≤ L ∧ ∀ x, vInf M b x ≤ K * (L + |x|) ^ M.p := by
  obtain ⟨K, L, hK, hL, h⟩ := value_uniform M hM b hb
  exact ⟨K, L, hK, hL, fun x => ciSup_le fun n => h n x⟩

omit hM hb in
lemma shift_L (L y d : ℝ) (hL : 1 ≤ L) (p : ℕ) :
    (L + |y - d|) ^ p ≤ (L + |y|) ^ p * (1 + |d|) ^ p := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have := abs_sub y d
  nlinarith [abs_nonneg y, abs_nonneg d, mul_nonneg (abs_nonneg y) (abs_nonneg d)]

/-- A common integrable dominating function for `v_n(y - ·)` and `v_∞(y - ·)`. -/
lemma dom (y : ℝ) : ∃ g : ℝ → ℝ, Integrable g M.μ ∧
    (∀ n d, |value M b n (y - d)| ≤ g d) ∧ ∀ d, |vInf M b (y - d)| ≤ g d := by
  haveI := hM.μ_prob
  obtain ⟨K, L, hK, hL, h⟩ := vInf_uniform M hM b hb
  refine ⟨fun d => K * (L + |y|) ^ M.p * (1 + |d|) ^ M.p, (hint M hM).const_mul _, ?_, ?_⟩
  · intro n d
    rw [abs_of_nonneg ((value_nice M hM b hb n).2.2.1 _)]
    calc value M b n (y - d) ≤ vInf M b (y - d) := value_le_vInf M hM b hb n _
      _ ≤ K * (L + |y - d|) ^ M.p := h _
      _ ≤ K * ((L + |y|) ^ M.p * (1 + |d|) ^ M.p) := by gcongr; exact shift_L L y d hL _
      _ = _ := by ring
  · intro d
    rw [abs_of_nonneg (vInf_nonneg M hM b hb _)]
    calc vInf M b (y - d) ≤ K * (L + |y - d|) ^ M.p := h _
      _ ≤ K * ((L + |y|) ^ M.p * (1 + |d|) ^ M.p) := by gcongr; exact shift_L L y d hL _
      _ = _ := by ring

lemma vInf_integrable (y : ℝ) : Integrable (fun d => vInf M b (y - d)) M.μ := by
  obtain ⟨g, hg, _, h2⟩ := dom M hM b hb y
  exact hg.mono' ((vInf_cont M hM b hb).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun d => by rw [Real.norm_eq_abs]; exact h2 d)

lemma E_tendsto (y : ℝ) : Tendsto (fun n => ∫ d, value M b n (y - d) ∂M.μ) atTop
    (𝓝 (∫ d, vInf M b (y - d) ∂M.μ)) := by
  obtain ⟨g, hg, h1, _⟩ := dom M hM b hb y
  apply tendsto_integral_of_dominated_convergence g
  · intro n
    exact ((value_nice M hM b hb n).2.1.continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact hg
  · exact fun n => Eventually.of_forall fun d => by rw [Real.norm_eq_abs]; exact h1 n d
  · exact Eventually.of_forall fun d => vInf_tendsto M hM b hb (y - d)

lemma J_tendsto (y : ℝ) : Tendsto (fun n => J M b (n + 1) y) atTop (𝓝 (JInf M b y)) := by
  have := ((E_tendsto M hM b hb y).const_mul M.α).const_add (M.c * y + M.G y)
  exact this

lemma JInf_convex : ConvexOn ℝ univ (JInf M b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have h1 := J_tendsto M hM b hb (s • x + t • y)
  have h2 := ((J_tendsto M hM b hb x).const_smul s).add ((J_tendsto M hM b hb y).const_smul t)
  exact le_of_tendsto_of_tendsto' h1 h2 fun n =>
    (facts M hM b hb n).J_cvx.2 (mem_univ x) (mem_univ y) hs ht hst

lemma JInf_cont : Continuous (JInf M b) :=
  continuousOn_univ.mp ((JInf_convex M hM b hb).continuousOn isOpen_univ)

lemma JInf_ge (y : ℝ) : M.c * y + M.G y ≤ JInf M b y := by
  have : 0 ≤ ∫ d, vInf M b (y - d) ∂M.μ := integral_nonneg fun d => vInf_nonneg M hM b hb _
  have := mul_nonneg hM.α_pos.le this
  show _ ≤ M.c * y + M.G y + M.α * _
  linarith

lemma JInf_least : IsLeast (minimizers (JInf M b)) (yInfStar M b) :=
  InvMin.least_min (JInf_cont M hM b hb) (tendsto_atTop_mono (JInf_ge M hM b hb) hM.cG_tendsto)

lemma value_one_ge (x : ℝ) : M.G (baseStock b (yStar M b 1) x) ≤ value M b 1 x := by
  have F := facts M hM b hb 0
  show _ ≤ -M.c * x + I M b 1 x
  rw [F.I_eq]
  have hm := InvMin.bs_mem (a := yStar M b 1) hb x
  have e : J M b 1 (baseStock b (yStar M b 1) x) = M.c * baseStock b (yStar M b 1) x +
      M.G (baseStock b (yStar M b 1) x) + M.α * ∫ d, value M b 0 (baseStock b (yStar M b 1) x - d) ∂M.μ := rfl
  have h0 : ∫ d, value M b 0 (baseStock b (yStar M b 1) x - d) ∂M.μ = 0 := by
    show ∫ d, (0:ℝ) ∂M.μ = 0; simp
  rw [e, h0]
  have : M.c * x ≤ M.c * baseStock b (yStar M b 1) x := mul_le_mul_of_nonneg_left hm.1 hM.c_nonneg
  linarith

lemma vInf_cocompact : Tendsto (vInf M b) (cocompact ℝ) atTop := by
  have hG := hM.G_tendsto
  rw [cocompact_eq_atBot_atTop] at hG ⊢
  have hbs : Tendsto (baseStock b (yStar M b 1)) (atBot ⊔ atTop) (atBot ⊔ atTop) := by
    apply Tendsto.sup
    · exact (tendsto_atBot_mono (fun x => (InvMin.bs_mem (a := yStar M b 1) hb x).2)
        (tendsto_atBot_add_const_right _ b tendsto_id)).mono_right le_sup_left
    · exact (tendsto_atTop_mono (fun x => (InvMin.bs_mem (a := yStar M b 1) hb x).1)
        tendsto_id).mono_right le_sup_right
  have h1 := hG.comp hbs
  refine tendsto_atTop_mono (fun x => ?_) h1
  exact (value_one_ge M hM b hb x).trans (value_le_vInf M hM b hb 1 x)

end CapacitatedInventory.Discounted.InvStep
end

section  -- helper module InvT4c
open MeasureTheory Filter Topology Set InvCore

namespace CapacitatedInventory.Discounted.InvStep

variable (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b)
include hM hb

lemma ae_nonneg : ∀ᵐ d ∂M.μ, 0 ≤ d := by
  rw [ae_iff]
  have : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext; simp
  rw [this]; exact hM.demand_nonneg

lemma dv_le (m : ℕ) (z : ℝ) (hz : z ≤ yStar M b (m + 1)) :
    deriv (value M b (m + 1)) z ≤ deriv (value M b m) z := by
  have hd := (def_all M hM b hb m).1
  cases m with
  | zero =>
    rw [deriv_value_succ M hM b hb, deriv_value_zero]
    have := hd z hz
    rw [deriv_I_zero] at this
    linarith [hM.c_nonneg]
  | succ k =>
    rw [deriv_value_succ M hM b hb, deriv_value_succ M hM b hb]
    linarith [hd z hz]

lemma ystar_mono : Monotone (fun n => yStar M b (n + 1)) :=
  monotone_nat_of_le_succ fun n => (def_all M hM b hb n).2.2

lemma diff_antitone (k : ℕ) :
    AntitoneOn (fun z => value M b (k + 1) z - value M b k z) (Iic (yStar M b (k + 1))) := by
  have d1 := (value_nice M hM b hb (k + 1)).2.1.differentiable one_ne_zero
  have d0 := (value_nice M hM b hb k).2.1.differentiable one_ne_zero
  apply antitoneOn_of_deriv_nonpos (convex_Iic _) (d1.sub d0).continuous.continuousOn
    (d1.sub d0).differentiableOn
  intro z hz
  rw [interior_Iic] at hz
  rw [deriv_sub (d1 z) (d0 z)]
  linarith [dv_le M hM b hb k z (le_of_lt hz)]

lemma gap_antitone (n : ℕ) :
    AntitoneOn (fun z => vInf M b z - value M b n z) (Iic (yStar M b (n + 1))) := by
  -- partial gaps
  have hpart : ∀ j, AntitoneOn (fun z => value M b (n + j) z - value M b n z)
      (Iic (yStar M b (n + 1))) := by
    intro j
    induction j with
    | zero => intro x _ y _ _; simp
    | succ j ih =>
      intro x hx y hy hxy
      have h := diff_antitone M hM b hb (n + j)
      have hsub : Iic (yStar M b (n + 1)) ⊆ Iic (yStar M b (n + j + 1)) :=
        Iic_subset_Iic.mpr (ystar_mono M hM b hb (by omega))
      have h1 : value M b (n + j + 1) y - value M b (n + j) y ≤
          value M b (n + j + 1) x - value M b (n + j) x := h (hsub hx) (hsub hy) hxy
      have h2 : value M b (n + j) y - value M b n y ≤ value M b (n + j) x - value M b n x :=
        ih hx hy hxy
      show value M b (n + j + 1) y - value M b n y ≤ value M b (n + j + 1) x - value M b n x
      linarith
  intro x hx y hy hxy
  have hj : Tendsto (fun j : ℕ => n + j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left j n) tendsto_id
  have tx : Tendsto (fun j => value M b (n + j) x - value M b n x) atTop
      (𝓝 (vInf M b x - value M b n x)) :=
    ((vInf_tendsto M hM b hb x).comp hj).sub_const _
  have ty : Tendsto (fun j => value M b (n + j) y - value M b n y) atTop
      (𝓝 (vInf M b y - value M b n y)) :=
    ((vInf_tendsto M hM b hb y).comp hj).sub_const _
  exact le_of_tendsto_of_tendsto' ty tx fun j => hpart j hx hy hxy

lemma J_le_JInf (n : ℕ) (y : ℝ) : J M b (n + 1) y ≤ JInf M b y := by
  have : ∫ d, value M b n (y - d) ∂M.μ ≤ ∫ d, vInf M b (y - d) ∂M.μ :=
    integral_mono (integrable_value M hM b hb n y) (vInf_integrable M hM b hb y)
      fun d => value_le_vInf M hM b hb n _
  show M.c * y + M.G y + M.α * _ ≤ M.c * y + M.G y + M.α * _
  have := mul_le_mul_of_nonneg_left this hM.α_pos.le
  linarith

lemma J_mono {m n : ℕ} (h : m ≤ n) (y : ℝ) : J M b (m + 1) y ≤ J M b (n + 1) y := by
  have : ∫ d, value M b m (y - d) ∂M.μ ≤ ∫ d, value M b n (y - d) ∂M.μ :=
    integral_mono (integrable_value M hM b hb m y) (integrable_value M hM b hb n y)
      fun d => value_monotone M hM b hb _ h
  show M.c * y + M.G y + M.α * _ ≤ M.c * y + M.G y + M.α * _
  have := mul_le_mul_of_nonneg_left this hM.α_pos.le
  linarith

lemma ystar_le_inf (n : ℕ) : yStar M b (n + 1) ≤ yInfStar M b := by
  by_contra h
  push Not at h
  set y := yInfStar M b
  set a := yStar M b (n + 1)
  have F := facts M hM b hb n
  -- J_{n+1}(y) > J_{n+1}(a)
  have hJ : J M b (n + 1) a < J M b (n + 1) y := by
    rcases (F.J_least.1 y).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : y ∈ minimizers (J M b (n + 1)) := fun z => h1 ▸ F.J_least.1 z
      exact absurd (F.J_least.2 this) (not_le.mpr h)
  -- gap comparison
  have hgap : ∫ d, (vInf M b (a - d) - value M b n (a - d)) ∂M.μ ≤
      ∫ d, (vInf M b (y - d) - value M b n (y - d)) ∂M.μ := by
    apply integral_mono_ae ((vInf_integrable M hM b hb a).sub (integrable_value M hM b hb n a))
      ((vInf_integrable M hM b hb y).sub (integrable_value M hM b hb n y))
    filter_upwards [ae_nonneg M hM b hb] with d hd
    exact gap_antitone M hM b hb n (show y - d ≤ a by linarith) (show a - d ≤ a by linarith)
      (by linarith)
  rw [integral_sub (vInf_integrable M hM b hb a) (integrable_value M hM b hb n a),
    integral_sub (vInf_integrable M hM b hb y) (integrable_value M hM b hb n y)] at hgap
  have eJ : ∀ z, JInf M b z - J M b (n + 1) z =
      M.α * (∫ d, vInf M b (z - d) ∂M.μ - ∫ d, value M b n (z - d) ∂M.μ) := by
    intro z
    show M.c * z + M.G z + M.α * _ - (M.c * z + M.G z + M.α * _) = _
    ring
  have := mul_le_mul_of_nonneg_left hgap hM.α_pos.le
  have hmin := (JInf_least M hM b hb).1 a
  have e1 := eJ a
  have e2 := eJ y
  linarith

lemma ystar_tendsto : Tendsto (fun n => yStar M b n) atTop (𝓝 (yInfStar M b)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hbdd : BddAbove (range fun n => yStar M b (n + 1)) :=
    ⟨yInfStar M b, by rintro _ ⟨n, rfl⟩; exact ystar_le_inf M hM b hb n⟩
  have ht := tendsto_atTop_ciSup (ystar_mono M hM b hb) hbdd
  set L := ⨆ n, yStar M b (n + 1)
  have hL : L ≤ yInfStar M b := ciSup_le fun n => ystar_le_inf M hM b hb n
  have hmin : L ∈ minimizers (JInf M b) := by
    intro z
    have hm : ∀ m, J M b (m + 1) L ≤ JInf M b z := by
      intro m
      have hc := (facts M hM b hb m).J_cd.continuous
      have t1 : Tendsto (fun n => J M b (m + 1) (yStar M b (n + 1))) atTop (𝓝 (J M b (m + 1) L)) :=
        (hc.tendsto L).comp ht
      apply le_of_tendsto t1
      filter_upwards [eventually_ge_atTop m] with n hn
      calc J M b (m + 1) (yStar M b (n + 1)) ≤ J M b (n + 1) (yStar M b (n + 1)) :=
            J_mono M hM b hb hn _
        _ ≤ J M b (n + 1) z := (facts M hM b hb n).J_least.1 z
        _ ≤ JInf M b z := J_le_JInf M hM b hb n z
    exact le_of_tendsto' (J_tendsto M hM b hb L) hm
  have : yInfStar M b ≤ L := (JInf_least M hM b hb).2 hmin
  have hLe : L = yInfStar M b := le_antisymm hL this
  rw [← hLe]; exact ht

end CapacitatedInventory.Discounted.InvStep
end

open Filter Topology
open CapacitatedInventory.Discounted CapacitatedInventory.Discounted.InvStep

theorem solution (M : Data) (hM : M.Standing) :
    AntitoneOn (fun b => yInfStar M b) (Set.Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ h
  rcases h.lt_or_eq with h | h
  · have t1 := ystar_tendsto M hM b₁ hb₁
    have t2 := ystar_tendsto M hM b₂ hb₂
    apply le_of_tendsto_of_tendsto t2 t1
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact T3.ystar_of_deriv M hM b₁ b₂ hb₁ h m (T3.deriv_cmp M hM b₁ b₂ hb₁ h m)
  · rw [h]
