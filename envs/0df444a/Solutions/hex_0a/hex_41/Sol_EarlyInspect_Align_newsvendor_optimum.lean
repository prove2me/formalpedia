-- Prove2me | solution 1 for EarlyInspect.Align.newsvendor_optimum
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:13:58.041922+00:00
-- url     : https://prove2.me/submissions/b839ad60-677e-4c26-a3fe-0060aca4c430

import Mathlib
import Definitions.hex_1c.hex_16.Def_InventoryControl_newsboy
import Definitions.hex_cb.hex_0b.Def_EarlyInspect_Align_Model

open MeasureTheory ProbabilityTheory InventoryControl Set

namespace NewsvendorOpt

lemma var_ne (σ : ℝ) (hσ : 0 < σ) : Real.toNNReal (σ ^ 2) ≠ 0 := by
  simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity

lemma cdf_eq_Φ (μ σ S : ℝ) (hσ : 0 < σ) :
    (newsboyDemand μ σ).real (Iic S) = EarlyInspect.Align.Φ ((S - μ) / σ) := by
  have hmap : (newsboyDemand μ σ).map (fun x => (x - μ) / σ) = gaussianReal 0 1 := by
    have h1 : (fun x : ℝ => (x - μ) / σ) = (· / σ) ∘ (· - μ) := rfl
    rw [newsboyDemand_eq, h1, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_sub_const, gaussianReal_map_div_const]
    congr 1
    · simp
    · ext; simp [hσ.le, (pow_pos hσ 2).ne']
  rw [EarlyInspect.Align.Φ, cdf_eq_real, ← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [div_le_div_iff_of_pos_right hσ]; constructor <;> intro h <;> linarith

lemma deriv_first (μ σ S : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun S => ∫ x, max (S - x) 0 ∂(newsboyDemand μ σ))
      (EarlyInspect.Align.Φ ((S - μ) / σ)) S := by
  set N := newsboyDemand μ σ
  have hint : Integrable id N :=
    (memLp_id_gaussianReal (μ := μ) (v := Real.toNNReal (σ ^ 2)) 1).integrable le_rfl
  have hnull : ∀ᵐ x ∂N, x ≠ S := by
    have : N {S} = 0 := by
      simp only [N, newsboyDemand_eq]
      have := nullSingletonClass_gaussianReal (μ := μ) (var_ne σ hσ)
      exact measure_singleton S
    exact measure_eq_zero_iff_ae_notMem.mp this |>.mono fun x hx => by simpa using hx
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (μ := N)
    (F := fun S x => max (S - x) 0) (F' := (Iio S).indicator (fun _ => (1 : ℝ)))
    (bound := fun _ => 1) (s := univ) (x₀ := S) Filter.univ_mem
    (Filter.Eventually.of_forall fun _ => by fun_prop)
    (by
      refine Integrable.mono' ((integrable_const |S|).add hint.abs) (by fun_prop) ?_
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [Real.norm_eq_abs, Pi.add_apply, id]
      rw [abs_le]; constructor
      · have := le_max_right (S - x) 0; have := abs_nonneg S; have := abs_nonneg x; linarith
      · rcases le_total (S - x) 0 with h | h
        · rw [max_eq_right h]; positivity
        · rw [max_eq_left h]; have := le_abs_self S; have := neg_abs_le x; linarith)
    ((measurable_const.indicator measurableSet_Iio).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      have : LipschitzWith 1 (fun S : ℝ => max (S - x) 0) :=
        LipschitzWith.of_dist_le_mul fun a b => by
          simp only [Real.dist_eq, NNReal.coe_one, one_mul]
          calc |max (a - x) 0 - max (b - x) 0| ≤ |(a - x) - (b - x)| := abs_max_sub_max_le_abs _ _ _
            _ = |a - b| := by ring_nf
      simpa using this.lipschitzOnWith (s := univ))
    (integrable_const _)
    (hnull.mono fun x hx => by
      rcases lt_or_gt_of_ne hx with h | h
      · have hd : HasDerivAt (fun S' => S' - x) 1 S := (hasDerivAt_id S).sub_const x
        refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp [h])
        filter_upwards [lt_mem_nhds h] with y hy
        exact max_eq_left (by linarith)
      · refine ((hasDerivAt_const S (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by simp [not_lt.mpr h.le])
        filter_upwards [gt_mem_nhds h] with y hy
        exact max_eq_right (by linarith))
  refine h.congr_deriv ?_
  rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one, ← cdf_eq_Φ μ σ S hσ]
  simp only [N, newsboyDemand_eq]
  have := nullSingletonClass_gaussianReal (μ := μ) (var_ne σ hσ)
  exact (measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal μ (Real.toNNReal (σ ^ 2))) (a := S)))


lemma Φ_strictMono : StrictMono EarlyInspect.Align.Φ := by
  intro a b hab
  have h1 : (gaussianReal 0 1) (Ioc a b) = ENNReal.ofReal (EarlyInspect.Align.Φ b - EarlyInspect.Align.Φ a) := by
    rw [EarlyInspect.Align.Φ, EarlyInspect.Align.Φ, ← StieltjesFunction.measure_Ioc, measure_cdf]
  have h2 : (gaussianReal 0 1) (Ioc a b) ≠ 0 := by
    intro h
    have := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
    simp [Real.volume_Ioc] at this
    linarith
  rw [h1] at h2
  have := ENNReal.ofReal_eq_zero.not.mp h2
  linarith

lemma loss_eq (co cu S x : ℝ) :
    newsboyLoss co cu S x = (co + cu) * max (S - x) 0 - cu * S + cu * x := by
  unfold newsboyLoss
  rcases le_total (S - x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma cost_eq (co cu μ σ S : ℝ) :
    newsboyCost co cu μ σ S =
      (co + cu) * (∫ x, max (S - x) 0 ∂(newsboyDemand μ σ)) - cu * S + cu * μ := by
  set N := newsboyDemand μ σ
  have hint : Integrable id N :=
    (memLp_id_gaussianReal (μ := μ) (v := Real.toNNReal (σ ^ 2)) 1).integrable le_rfl
  have hA : Integrable (fun x => max (S - x) 0) N := by
    refine Integrable.mono' ((integrable_const |S|).add hint.abs) (by fun_prop) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Real.norm_eq_abs, Pi.add_apply, id]
    rw [abs_le]; constructor
    · have := le_max_right (S - x) 0; have := abs_nonneg S; have := abs_nonneg x; linarith
    · rcases le_total (S - x) 0 with h | h
      · rw [max_eq_right h]; positivity
      · rw [max_eq_left h]; have := le_abs_self S; have := neg_abs_le x; linarith
  have hμ : ∫ x, x ∂N = μ := by simp only [N, newsboyDemand_eq]; exact integral_id_gaussianReal
  unfold newsboyCost
  simp_rw [loss_eq]
  change ∫ x, (co + cu) * max (S - x) 0 - cu * S + cu * x ∂N = _
  have H1 := integral_add (μ := N) ((hA.const_mul (co + cu)).sub (integrable_const (cu * S)))
    (hint.const_mul cu)
  have H2 := integral_sub (μ := N) (hA.const_mul (co + cu)) (integrable_const (cu * S))
  simp only [id, Pi.sub_apply] at H1
  rw [H1, H2, integral_const_mul (co + cu), integral_const, integral_const_mul cu (fun a => a), hμ]
  simp [N]

lemma cost_deriv (co cu μ σ S : ℝ) (hσ : 0 < σ) :
    HasDerivAt (newsboyCost co cu μ σ)
      ((co + cu) * EarlyInspect.Align.Φ ((S - μ) / σ) - cu) S := by
  have h := (((deriv_first μ σ S hσ).const_mul (co + cu)).sub ((hasDerivAt_id S).const_mul cu)).add_const (cu * μ)
  have he : newsboyCost co cu μ σ = fun S => (co + cu) * (∫ x, max (S - x) 0 ∂(newsboyDemand μ σ)) - cu * id S + cu * μ := by
    funext S; rw [cost_eq]; rfl
  rw [he]; simpa using h

lemma argmin_of_valley (f : ℝ → ℝ) (a : ℝ) (h1 : StrictAntiOn f (Iic a)) (h2 : StrictMonoOn f (Ici a)) :
    {S : ℝ | ∀ S' : ℝ, f S ≤ f S'} = {a} ∧
      ∀ I : ℝ, EarlyInspect.Align.argminFrom f I = {max I a} := by
  have hlt : ∀ S, S ≠ a → f a < f S := by
    intro S hS
    rcases lt_or_gt_of_ne hS with h | h
    · exact h1 (mem_Iic.2 h.le) (mem_Iic.2 le_rfl) h
    · exact h2 (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h
  have hle : ∀ S, f a ≤ f S := fun S => by
    by_cases h : S = a
    · rw [h]
    · exact (hlt S h).le
  refine ⟨?_, fun I => ?_⟩
  · ext S
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro h; by_contra hS; exact absurd (h a) (not_le.2 (hlt S hS))
    · rintro rfl; exact hle
  · -- the constrained minimizer
    have hm : ∀ S', I ≤ S' → S' ≠ max I a → f (max I a) < f S' := by
      intro S' hI hne
      rcases le_total I a with hIa | hIa
      · rw [max_eq_right hIa] at hne ⊢; exact hlt S' hne
      · rw [max_eq_left hIa] at hne ⊢
        exact h2 (mem_Ici.2 hIa) (mem_Ici.2 (hIa.trans hI)) (lt_of_le_of_ne hI (Ne.symm hne))
    ext S
    simp only [EarlyInspect.Align.argminFrom, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hI, h⟩
      by_contra hS
      exact absurd (h _ (le_max_left I a)) (not_le.2 (hm S hI hS))
    · rintro rfl
      refine ⟨le_max_left I a, fun S' hS' => ?_⟩
      by_cases h : S' = max I a
      · rw [h]
      · exact (hm S' hS' h).le

end NewsvendorOpt

open EarlyInspect.Align in
theorem solution (co cu μ σ zhat : ℝ) (hco : 0 < co) (hcu : 0 < cu) (hσ : 0 < σ)
    (hzhat : Φ zhat = cu / (co + cu)) :
    {S : ℝ | ∀ S' : ℝ, newsboyCost co cu μ σ S ≤ newsboyCost co cu μ σ S'} = {μ + zhat * σ} ∧
      ∀ I : ℝ, argminFrom (newsboyCost co cu μ σ) I = {max I (μ + zhat * σ)} := by
  have hc : 0 < co + cu := by linarith
  have hz : (co + cu) * Φ zhat - cu = 0 := by rw [hzhat]; field_simp; ring
  have hd := fun S => NewsvendorOpt.cost_deriv co cu μ σ S hσ
  have key : ∀ S, ((S - μ) / σ < zhat ↔ S < μ + zhat * σ) := fun S => by
    rw [div_lt_iff₀ hσ]; constructor <;> intro h <;> linarith
  have key' : ∀ S, (zhat < (S - μ) / σ ↔ μ + zhat * σ < S) := fun S => by
    rw [lt_div_iff₀ hσ]; constructor <;> intro h <;> linarith
  apply NewsvendorOpt.argmin_of_valley
  · refine strictAntiOn_of_deriv_neg (convex_Iic _) (fun S _ => (hd S).continuousAt.continuousWithinAt) ?_
    intro S hS
    rw [interior_Iic, mem_Iio] at hS
    rw [(hd S).deriv]
    have := NewsvendorOpt.Φ_strictMono ((key S).2 hS)
    nlinarith
  · refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun S _ => (hd S).continuousAt.continuousWithinAt) ?_
    intro S hS
    rw [interior_Ici, mem_Ioi] at hS
    rw [(hd S).deriv]
    have := NewsvendorOpt.Φ_strictMono ((key' S).2 hS)
    nlinarith
