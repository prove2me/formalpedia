-- Prove2me | solution 1 for EthierKurtz.levy_type_martingale_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:59:29.913852+00:00
-- url     : https://prove2.me/submissions/2fc1b645-bb86-405a-9443-44e262ab2d8e

import Mathlib
import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem
import Theorems.hex_4f.hex_0e.Thm_EthierKurtz_process_fdd_compactness
import Theorems.hex_16.hex_b4.Thm_EthierKurtz_levy_type_solutions_tight_of_measurable
import Theorems.hex_0a.hex_95.Thm_EthierKurtz_levy_type_occupation_bound
import Theorems.hex_f3.hex_2a.Thm_EthierKurtz_levy_type_martingale_existence_continuous_drift
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
namespace LevyEA
variable {d : ℕ}
lemma measurable_time_comp {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) :
    Measurable (fun p : ℝ × Ω => G p.1 (X p.1.toNNReal p.2)) := by
  have h1 : Measurable (fun p : ℝ × Ω => X p.1.toNNReal p.2) :=
    hX.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  exact hGm.comp (measurable_fst.prodMk h1)
lemma integral_time_swap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (H : Ω → ℝ) (hHm : Measurable H) (CH : ℝ)
    (hHb : ∀ w, |H w| ≤ CH) (s t : ℝ) (hst : s ≤ t) :
    ∫ w, (∫ u in s..t, G u (X u.toNNReal w)) * H w ∂P =
      ∫ u in Set.Ioc s t, ∫ w, G u (X u.toNNReal w) * H w ∂P := by
  have hm := measurable_time_comp X hX G hGm
  have hF : Integrable (Function.uncurry fun (w : Ω) (u : ℝ) => G u (X u.toNNReal w) * H w)
      (P.prod (volume.restrict (Set.Ioc s t))) := by
    refine Integrable.of_bound ?_ (CG * CH) (ae_of_all _ fun p => ?_)
    · exact ((hm.comp measurable_swap).mul (hHm.comp measurable_fst)).aestronglyMeasurable
    · obtain ⟨w, u⟩ := p
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) (le_trans (abs_nonneg _) (hGb 0 0))
  rw [← integral_integral_swap hF]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hst, integral_mul_const]
lemma tendsto_time_integral {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (hGc : ∀ u, Continuous (G u)) (CG : ℝ) (hGb : ∀ u x, |G u x| ≤ CG)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (s t : ℝ) (hst : s ≤ t) :
    Tendsto (fun n => ∫ w, (∫ u in s..t, G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, (∫ u in s..t, G u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hCG0 : 0 ≤ CG := le_trans (abs_nonneg _) (hGb 0 0)
  have hHmX : ∀ n, Measurable (fun w => ∏ i, hh i (X n (r i) w)) := fun n =>
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp ((hX n).comp (measurable_const.prodMk measurable_id))
  have hHmY : Measurable (fun w => ∏ i, hh i (Y (r i) w)) :=
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp (hY.comp (measurable_const.prodMk measurable_id))
  rw [show (fun n => ∫ w, (∫ u in s..t, G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n) =
      fun n => ∫ u in Set.Ioc s t, ∫ w, G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w) ∂P n from
      funext fun n => integral_time_swap (P n) (X n) (hX n) G hGm CG hGb _ (hHmX n) CH
        (fun w => hHb _) s t hst]
  rw [integral_time_swap Q Y hY G hGm CG hGb _ hHmY CH (fun w => hHb _) s t hst]
  refine tendsto_integral_of_dominated_convergence (fun _ => CG * CH) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_)
  ·
    have hm := measurable_time_comp (X n) (hX n) G hGm
    have : Measurable (Function.uncurry fun (u : ℝ) (w : Ωs n) =>
        G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w)) :=
      hm.mul ((hHmX n).comp measurable_snd)
    exact (this.stronglyMeasurable.integral_prod_right' (ν := P n)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ w, |G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w)| ∂P n ≤ ∫ w, CG * CH ∂P n :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun w => by
              simp only [abs_mul]; exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) hCG0)
      _ = CG * CH := by simp
  ·
    let F : (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x => G u (x 0) * ∏ i, hh i (x i.succ), by
          refine ((hGc u).comp (continuous_apply 0)).mul (continuous_finset_prod _ fun i _ => ?_)
          exact (hh i).continuous.comp (continuous_apply _)⟩ (2 * (CG * CH)) (fun x y => by
          simp only [ContinuousMap.coe_mk, Real.dist_eq]
          refine (abs_sub _ _).trans ?_
          have h1 : ∀ z : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
              |G u (z 0) * ∏ i, hh i (z i.succ)| ≤ CG * CH := fun z => by
            rw [abs_mul]; exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) hCG0
          linarith [h1 x, h1 y])
    have := hfdd (k + 1) (Fin.cons u.toNNReal r) F
    simpa [F, Fin.cons_zero, Fin.cons_succ] using this
lemma measurable_time_integral {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (s t : ℝ) (hst : s ≤ t) :
    StronglyMeasurable (fun w => ∫ u in s..t, G u (X u.toNNReal w)) := by
  have hm := measurable_time_comp X hX G hGm
  simp_rw [intervalIntegral.integral_of_le hst]
  exact hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc s t))
lemma abs_time_integral_le (g : ℝ → ℝ) (CG : ℝ) (hg : ∀ u, |g u| ≤ CG) (s t : ℝ) (hst : s ≤ t) :
    |∫ u in s..t, g u| ≤ CG * (t - s) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := g) (C := CG)
    (fun u _ => by rw [Real.norm_eq_abs]; exact hg u)
  have e : |t - s| = t - s := abs_of_nonneg (sub_nonneg.mpr hst)
  rw [Real.norm_eq_abs, e] at this; exact this
lemma integrable_mp_integrand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ)
    (hfb : ∀ x, |f x| ≤ Cf) (H : Ω → ℝ) (hHm : Measurable H) (CH : ℝ) (hHb : ∀ w, |H w| ≤ CH)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Integrable (fun w => (f (X t w) - f (X s w) -
      ∫ u in (s : ℝ)..(t : ℝ), G u (X u.toNNReal w)) * H w) P := by
  have hXt : ∀ τ, Measurable (X τ) := fun τ => hX.comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound ?_ ((Cf + Cf + CG * ((t : ℝ) - s)) * CH) (ae_of_all _ fun w => ?_)
  · refine AEStronglyMeasurable.mul ?_ hHm.aestronglyMeasurable
    refine ((hf.measurable.comp (hXt t)).sub (hf.measurable.comp (hXt s))).aestronglyMeasurable.sub ?_
    exact (measurable_time_integral X hX G hGm s t hst).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have hCH : 0 ≤ CH := le_trans (abs_nonneg _) (hHb w)
    refine mul_le_mul_of_nonneg_right ?_ hCH |>.trans' (mul_le_mul_of_nonneg_left (hHb w) (abs_nonneg _))
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hfb _) (hfb _))) ?_)
    exact abs_time_integral_le _ CG (fun u => hGb _ _) s t hst
lemma tendsto_point_term {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (τ : ℝ≥0) :
    Tendsto (fun n => ∫ w, f (X n τ w) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, f (Y τ w) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hfb 0)
  let F : (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => f (x 0) * ∏ i, hh i (x i.succ), by
        refine (hf.comp (continuous_apply 0)).mul (continuous_finset_prod _ fun i _ => ?_)
        exact (hh i).continuous.comp (continuous_apply _)⟩ (2 * (Cf * CH)) (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        refine (abs_sub _ _).trans ?_
        have h1 : ∀ z : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
            |f (z 0) * ∏ i, hh i (z i.succ)| ≤ Cf * CH := fun z => by
          rw [abs_mul]; exact mul_le_mul (hfb _) (hHb _) (abs_nonneg _) hCf0
        linarith [h1 x, h1 y])
  have := hfdd (k + 1) (Fin.cons τ r) F
  simpa [F, Fin.cons_zero, Fin.cons_succ] using this
lemma mp_integral_split {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hZ : Measurable (fun z : ℝ≥0 × Ω => Z z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ)
    (hfb : ∀ x, |f x| ≤ Cf) (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (f (Z t w) - f (Z s w) - ∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) *
        ∏ i, hh i (Z (r i) w) ∂ρ =
      ∫ w, f (Z t w) * ∏ i, hh i (Z (r i) w) ∂ρ - ∫ w, f (Z s w) * ∏ i, hh i (Z (r i) w) ∂ρ -
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) * ∏ i, hh i (Z (r i) w) ∂ρ := by
  have hst' : (s : ℝ) ≤ t := hst
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hHm : Measurable (fun w => ∏ i, hh i (Z (r i) w)) :=
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp (hZ.comp (measurable_const.prodMk measurable_id))
  have hZt : ∀ τ, Measurable (Z τ) := fun τ => hZ.comp (measurable_const.prodMk measurable_id)
  have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hfb 0)
  have hi : ∀ τ, Integrable (fun w => f (Z τ w) * ∏ i, hh i (Z (r i) w)) ρ := fun τ =>
    Integrable.of_bound ((hf.measurable.comp (hZt τ)).mul hHm).aestronglyMeasurable (Cf * CH)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hfb _) (hHb _) (abs_nonneg _) hCf0)
  have hj : Integrable (fun w => (∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) *
      ∏ i, hh i (Z (r i) w)) ρ :=
    Integrable.of_bound (((measurable_time_integral Z hZ G hGm s t hst').aestronglyMeasurable).mul
      hHm.aestronglyMeasurable) (CG * ((t : ℝ) - s) * CH)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_time_integral_le _ CG (fun u => hGb _ _) s t hst') (hHb _)
          (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) (hGb 0 0)) (sub_nonneg.mpr hst')))
  simp_rw [sub_mul]
  rw [integral_sub ?_ hj, integral_sub (hi t) (hi s)]
  exact (hi t).sub (hi s)
lemma tendsto_mp_functional {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (hGc : ∀ u, Continuous (G u)) (CG : ℝ) (hGb : ∀ u x, |G u x| ≤ CG)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, (f (X n t w) - f (X n s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, (f (Y t w) - f (Y s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  have hst' : (s : ℝ) ≤ t := hst
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  rw [show (fun n => ∫ w, (f (X n t w) - f (X n s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n) =
      fun n => ∫ w, f (X n t w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, f (X n s w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, (∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n from
      funext fun n => mp_integral_split (P n) (X n) (hX n) G hGm CG hGb f hf Cf hfb s t hst k r hh,
      mp_integral_split Q Y hY G hGm CG hGb f hf Cf hfb s t hst k r hh]
  refine ((tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh t).sub
    (tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh s)).sub ?_
  exact tendsto_time_integral P X hX Q Y hY hfdd G hGm hGc CG hGb k r hh s t hst'
end LevyEA
end
section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace LevyEA
variable {d : ℕ}
section occ
variable {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
  (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
  (s t : ℝ)
def occMap (q : Ω' × ℝ) : ℝ × EuclideanSpace ℝ (Fin d) := (q.2, Y q.2.toNNReal q.1)
include hY in
lemma measurable_occMap : Measurable (occMap Y) :=
  measurable_snd.prodMk (hY.comp (measurable_snd.real_toNNReal.prodMk measurable_fst))
noncomputable def occ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (Q.prod (volume.restrict (Ioc s t))).map (occMap Y)
instance : IsFiniteMeasure (volume.restrict (Ioc s t)) :=
  isFiniteMeasure_restrict.mpr (by simp)
instance : IsFiniteMeasure (occ Q Y s t) := by
  unfold occ; infer_instance
include hY in
lemma occ_integral (hst : s ≤ t) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hg : Measurable g)
    (B : ℝ) (hgB : ∀ z, |g z| ≤ B) :
    ∫ z, g z ∂(occ Q Y s t) = ∫ w, (∫ u in s..t, g (u, Y u.toNNReal w)) ∂Q := by
  unfold occ
  rw [integral_map (measurable_occMap Y hY).aemeasurable hg.aestronglyMeasurable]
  have hint : Integrable (fun q : Ω' × ℝ => g (occMap Y q)) (Q.prod (volume.restrict (Ioc s t))) :=
    Integrable.of_bound (hg.comp (measurable_occMap Y hY)).aestronglyMeasurable B
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hgB _)
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [occMap]
  rw [intervalIntegral.integral_of_le hst]
include hY in
lemma occ_open_le (hs : 0 ≤ s) (hst : s ≤ t) (p C1 : ℝ) (hp : 0 < p) (hC1 : 0 ≤ C1)
    (hKY : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
      eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
      ∫ w, (∫ u in s..t, g (u, Y u.toNNReal w)) ∂Q ≤
        C1 * (eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal)
    (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) (hU : IsOpen U) (hUf : volume U ≠ ∞) :
    occ Q Y s t U ≤ ENNReal.ofReal C1 * volume U ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hUp : eLpNorm (U.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal p) volume = volume U ^ (1 / p) := by
    rw [eLpNorm_indicator_const hU.measurableSet hp0 ENNReal.ofReal_ne_top, hpt]
    simp
  have hUpf : volume U ^ (1 / p) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hUf
  rw [hU.measure_eq_iSup_isCompact (occ Q Y s t)]
  refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
  obtain ⟨f, hf1, hf0, -, hf01⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKU)
  have hfle : ∀ z, (Icc s t ×ˢ univ).indicator f z ≤ U.indicator (fun _ => (1 : ℝ)) z := by
    intro z
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz]
      by_cases hz' : z ∈ Icc s t ×ˢ univ
      · rw [Set.indicator_of_mem hz']; exact (hf01 z).2
      · rw [Set.indicator_of_notMem hz']; norm_num
    · rw [Set.indicator_of_notMem hz]
      by_cases hz' : z ∈ Icc s t ×ˢ univ
      · rw [Set.indicator_of_mem hz', hf0 hz]; rfl
      · rw [Set.indicator_of_notMem hz']
  have hnorm : eLpNorm ((Icc s t ×ˢ univ).indicator f) (ENNReal.ofReal p) volume ≤ volume U ^ (1 / p) := by
    rw [← hUp]
    refine eLpNorm_mono fun z => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun z _ => (hf01 z).1) z),
      abs_of_nonneg (Set.indicator_nonneg (fun z _ => zero_le_one) z)]
    exact hfle z
  have hfin : eLpNorm ((Icc s t ×ˢ univ).indicator f) (ENNReal.ofReal p) volume ≠ ∞ :=
    ne_top_of_le_ne_top hUpf hnorm
  have hbound := hKY f f.continuous (fun z => (hf01 z).1) (fun z => (hf01 z).2) hfin
  have hfB : ∀ z, |f z| ≤ 1 := fun z => by rw [abs_of_nonneg (hf01 z).1]; exact (hf01 z).2
  have hocc := occ_integral Q Y hY s t hst f f.continuous.measurable 1 hfB
  have hfint : Integrable f (occ Q Y s t) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hfB z)
  calc occ Q Y s t K = ∫⁻ z, K.indicator 1 z ∂(occ Q Y s t) := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂(occ Q Y s t) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ K
        · rw [Set.indicator_of_mem hz, hf1 hz]; simp
        · rw [Set.indicator_of_notMem hz]; exact zero_le'
    _ = ENNReal.ofReal (∫ z, f z ∂(occ Q Y s t)) :=
        (ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ fun z => (hf01 z).1)).symm
    _ ≤ ENNReal.ofReal (C1 * (volume U ^ (1 / p)).toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hocc]
        refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hC1)
        exact ENNReal.toReal_mono hUpf hnorm
    _ = ENNReal.ofReal C1 * volume U ^ (1 / p) := by
        rw [ENNReal.ofReal_mul hC1, ENNReal.ofReal_toReal hUpf]
instance instOuterRegVolProd :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).OuterRegular := by
  show (volume.prod volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).OuterRegular
  infer_instance
include hY in
lemma occ_null (hs : 0 ≤ s) (hst : s ≤ t) (p C1 : ℝ) (hp : 0 < p) (hC1 : 0 ≤ C1)
    (hKY : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
      eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
      ∫ w, (∫ u in s..t, g (u, Y u.toNNReal w)) ∂Q ≤
        C1 * (eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal)
    (N : Set (ℝ × EuclideanSpace ℝ (Fin d))) (hN : volume N = 0) :
    occ Q Y s t N = 0 := by
  by_contra hne
  have hpos : 0 < (occ Q Y s t N).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  set v := (occ Q Y s t N).toReal with hv
  set r : ℝ := v / (2 * (C1 + 1)) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨U, hNU, hUo, hUlt⟩ := Set.exists_isOpen_lt_of_lt N (ENNReal.ofReal (r ^ p))
    (by rw [hN]; exact ENNReal.ofReal_pos.mpr (by positivity))
  have hUf : volume U ≠ ∞ := ne_top_of_lt hUlt
  have h1 := occ_open_le Q Y hY s t hs hst p C1 hp hC1 hKY U hUo hUf
  have h2 : volume U ^ (1 / p) ≤ ENNReal.ofReal r := by
    calc volume U ^ (1 / p) ≤ ENNReal.ofReal (r ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hUlt.le (by positivity)
      _ = ENNReal.ofReal r := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hr0.le,
            mul_one_div_cancel hp.ne', Real.rpow_one]
  have h3 : occ Q Y s t N ≤ ENNReal.ofReal (C1 * r) := by
    calc occ Q Y s t N ≤ occ Q Y s t U := measure_mono hNU
      _ ≤ ENNReal.ofReal C1 * volume U ^ (1 / p) := h1
      _ ≤ ENNReal.ofReal C1 * ENNReal.ofReal r := by gcongr
      _ = ENNReal.ofReal (C1 * r) := (ENNReal.ofReal_mul hC1).symm
  have h4 : v ≤ C1 * r := by
    rw [hv]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  have h5 : C1 * r < v := by
    rw [hr, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith
include hY in
lemma ae_occ_notMem (hs : 0 ≤ s) (hst : s ≤ t) (p C1 : ℝ) (hp : 0 < p) (hC1 : 0 ≤ C1)
    (hKY : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
      eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
      ∫ w, (∫ u in s..t, g (u, Y u.toNNReal w)) ∂Q ≤
        C1 * (eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal)
    (P : ℝ × EuclideanSpace ℝ (Fin d) → Prop) (hP : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ q ∂(Q.prod (volume.restrict (Ioc s t))), P (occMap Y q) := by
  rw [ae_iff] at hP ⊢
  set N := {z | ¬ P z}
  have hT := occ_null Q Y hY s t hs hst p C1 hp hC1 hKY (toMeasurable volume N)
    (by rw [measure_toMeasurable]; exact hP)
  unfold occ at hT
  rw [Measure.map_apply (measurable_occMap Y hY) (measurableSet_toMeasurable _ _)] at hT
  exact measure_mono_null (fun q hq => subset_toMeasurable volume N hq) hT
end occ
end LevyEA
end
section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction
namespace LevyEA
variable {d : ℕ}
lemma time_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hZ : Measurable (fun z : ℝ≥0 × Ω => Z z.1 z.2))
    (Γ1 Γ2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h1m : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Γ1 p.1 p.2))
    (h2m : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Γ2 p.1 p.2)) (CG : ℝ)
    (h1b : ∀ u x, |Γ1 u x| ≤ CG) (h2b : ∀ u x, |Γ2 u x| ≤ CG)
    (H : Ω → ℝ) (hHm : Measurable H) (CH : ℝ) (hCH : 0 ≤ CH) (hHb : ∀ w, |H w| ≤ CH) (s t : ℝ)
    (hst : s ≤ t) :
    |∫ w, (∫ u in s..t, Γ1 u (Z u.toNNReal w)) * H w ∂P -
        ∫ w, (∫ u in s..t, Γ2 u (Z u.toNNReal w)) * H w ∂P| ≤
      CH * ∫ w, (∫ u in s..t, |Γ1 u (Z u.toNNReal w) - Γ2 u (Z u.toNNReal w)|) ∂P := by
  have hCG : 0 ≤ CG := le_trans (abs_nonneg _) (h1b 0 0)
  have hZu : ∀ w, Measurable (fun u : ℝ => Z u.toNNReal w) := fun w =>
    hZ.comp (measurable_id.real_toNNReal.prodMk measurable_const)
  have hii : ∀ (Γ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Γ p.1 p.2) → (∀ u x, |Γ u x| ≤ CG) →
      ∀ w, IntervalIntegrable (fun u => Γ u (Z u.toNNReal w)) volume s t := by
    intro Γ hΓ hΓb w
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 ?_
    exact Measure.integrableOn_of_bounded (M := CG) (by simp)
      ((hΓ.comp (measurable_id.prodMk (hZu w))).aestronglyMeasurable)
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hΓb _ _)
  have hInt : ∀ (Γ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Γ p.1 p.2) → (∀ u x, |Γ u x| ≤ CG) →
      Integrable (fun w => (∫ u in s..t, Γ u (Z u.toNNReal w)) * H w) P := by
    intro Γ hΓ hΓb
    refine Integrable.of_bound ((measurable_time_integral Z hZ Γ hΓ s t hst).aestronglyMeasurable.mul
      hHm.aestronglyMeasurable) (CG * (t - s) * CH) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_time_integral_le _ CG (fun u => hΓb _ _) s t hst) (hHb w) (abs_nonneg _)
      (mul_nonneg hCG (sub_nonneg.mpr hst))
  have hdm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => |Γ1 p.1 p.2 - Γ2 p.1 p.2|) :=
    (h1m.sub h2m).abs
  have hdb : ∀ u x, |(fun u x => |Γ1 u x - Γ2 u x|) u x| ≤ CG + CG := fun u x => by
    simp only [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (h1b u x) (h2b u x))
  have hAint : Integrable (fun w => ∫ u in s..t, |Γ1 u (Z u.toNNReal w) - Γ2 u (Z u.toNNReal w)|) P := by
    refine Integrable.of_bound (measurable_time_integral Z hZ (fun u x => |Γ1 u x - Γ2 u x|) hdm s t
      hst).aestronglyMeasurable ((CG + CG) * (t - s)) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact abs_time_integral_le _ (CG + CG) (fun u => hdb _ _) s t hst
  rw [← integral_sub (hInt Γ1 h1m h1b) (hInt Γ2 h2m h2b), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun w => abs_nonneg _)
    (hAint.const_mul CH) (ae_of_all _ fun w => ?_))
  simp only
  rw [← sub_mul, ← intervalIntegral.integral_sub (hii Γ1 h1m h1b w) (hii Γ2 h2m h2b w), abs_mul, mul_comm]
  exact mul_le_mul (hHb w) (intervalIntegral.abs_integral_le_integral_abs hst) (abs_nonneg _) hCH
lemma ae_snd_mem_Ioc {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [SFinite Q] (s t : ℝ) :
    ∀ᵐ q ∂(Q.prod (volume.restrict (Ioc s t))), q.2 ∈ Ioc s t := by
  show ∀ᵐ q ∂(Q.prod (volume.restrict (Ioc s t))), q ∈ Prod.snd ⁻¹' Ioc s t
  exact (Measure.ae_prod_mem_iff_ae_ae_mem (measurable_snd measurableSet_Ioc)).mpr
    (ae_of_all _ fun w => ae_restrict_mem measurableSet_Ioc)
lemma mp_limit {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (Gn : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGnm : ∀ n, Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Gn n p.1 p.2))
    (hGnc : ∀ n u, Continuous (Gn n u)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (hGnb : ∀ n u x, |Gn n u x| ≤ CG)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0)
    (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ)
    (hMP : ∀ n, ∫ w, (f (X n t w) - f (X n s w) -
        ∫ u in (s : ℝ)..(t : ℝ), Gn n u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n = 0)
    (p C1 : ℝ) (hp : 1 ≤ p) (hC1 : 0 ≤ C1)
    (hKX : ∀ n (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), Measurable g → (∀ z, 0 ≤ g z) →
      (∀ z, g z ≤ B) →
      eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), g (u, X n u.toNNReal w)) ∂P n ≤
        C1 * (eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal)
    (hfin : ∀ n, eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator
      (fun z => |Gn n z.1 z.2 - G z.1 z.2|)) (ENNReal.ofReal p) volume ≠ ∞)
    (hLp : Tendsto (fun n => eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator
      (fun z => |Gn n z.1 z.2 - G z.1 z.2|)) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hae : ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))), 0 ≤ z.1 →
      Tendsto (fun n => Gn n z.1 z.2) atTop (𝓝 (G z.1 z.2))) :
    ∫ w, (f (Y t w) - f (Y s w) - ∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) *
      ∏ i, hh i (Y (r i) w) ∂Q = 0 := by
  have hst' : (s : ℝ) ≤ t := hst
  have hs0 : (0 : ℝ) ≤ s := s.2
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc (s : ℝ) t ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hCG : 0 ≤ CG := le_trans (abs_nonneg _) (hGb 0 0)
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hHmX : ∀ n, Measurable (fun w => ∏ i, hh i (X n (r i) w)) := fun n =>
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp ((hX n).comp (measurable_const.prodMk measurable_id))
  have hHmY : Measurable (fun w => ∏ i, hh i (Y (r i) w)) :=
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp (hY.comp (measurable_const.prodMk measurable_id))
  set D : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun n z => |Gn n z.1 z.2 - G z.1 z.2| with hD
  have hDm : ∀ n, Measurable (D n) := fun n => ((hGnm n).sub hGm).abs
  set δ : ℕ → ℝ := fun n => (eLpNorm (S.indicator (D n)) (ENNReal.ofReal p) volume).toReal with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp
    rw [ENNReal.toReal_zero] at this
    exact this
  have hδnn : ∀ n, 0 ≤ δ n := fun n => ENNReal.toReal_nonneg
  have hKY : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
      eLpNorm (S.indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), g (u, Y u.toNNReal w)) ∂Q ≤
        C1 * (eLpNorm (S.indicator g) (ENNReal.ofReal p) volume).toReal := by
    intro g hg hg0 hg1 hgf
    have hT := tendsto_time_integral P X hX Q Y hY hfdd (fun u x => g (u, x)) hg.measurable
      (fun u => hg.comp (continuous_const.prodMk continuous_id)) 1
      (fun u x => by rw [abs_of_nonneg (hg0 _)]; exact hg1 _) 0 Fin.elim0 (fun i => i.elim0) s t hst'
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hT
    exact le_of_tendsto' hT fun n => hKX n g 1 hg.measurable hg0 hg1 hgf
  set ρ := Q.prod (volume.restrict (Ioc (s : ℝ) t)) with hρ
  set e : ℕ → ℝ := fun m => ∫ w, (∫ u in (s : ℝ)..(t : ℝ),
    |Gn m u (Y u.toNNReal w) - G u (Y u.toNNReal w)|) ∂Q with he
  have he_eq : ∀ m, e m = ∫ q, D m (occMap Y q) ∂ρ := by
    intro m
    have h1 := occ_integral Q Y hY s t hst' (D m) (hDm m) (CG + CG) (fun z => by
      simp only [hD, abs_abs]; exact (abs_sub _ _).trans (add_le_add (hGnb _ _ _) (hGb _ _)))
    show ∫ w, (∫ u in (s : ℝ)..(t : ℝ), D m (u, Y u.toNNReal w)) ∂Q = _
    rw [← h1]
    unfold occ
    rw [integral_map (measurable_occMap Y hY).aemeasurable (hDm m).aestronglyMeasurable]
  have he0 : Tendsto e atTop (𝓝 0) := by
    rw [show e = fun m => ∫ q, D m (occMap Y q) ∂ρ from funext he_eq]
    have hae' := ae_occ_notMem Q Y hY s t hs0 hst' p C1 hp0 hC1 hKY _ hae
    rw [show (0 : ℝ) = ∫ q, (0 : ℝ) ∂ρ by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => CG + CG)
      (fun m => ((hDm m).comp (measurable_occMap Y hY)).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun q => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (add_le_add (hGnb _ _ _) (hGb _ _))
    · filter_upwards [hae', ae_snd_mem_Ioc Q s t] with q hq hq2
      have hconv := hq (by simp only [occMap]; exact le_trans hs0 hq2.1.le)
      have := (hconv.sub_const (G (occMap Y q).1 (occMap Y q).2)).abs
      simpa using this
  have hstep : ∀ m, |∫ w, f (Y t w) * ∏ i, hh i (Y (r i) w) ∂Q -
      ∫ w, f (Y s w) * ∏ i, hh i (Y (r i) w) ∂Q -
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q| ≤
        CH * C1 * δ m := by
    intro m
    have hlim := ((tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh t).sub
      (tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh s)).sub
      (tendsto_time_integral P X hX Q Y hY hfdd (Gn m) (hGnm m) (hGnc m) CG (hGnb m) k r hh s t hst')
    have hbound : ∀ n, |∫ w, f (X n t w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, f (X n s w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n| ≤
          CH * C1 * (δ n + δ m) := by
      intro n
      have hsplit := mp_integral_split (P n) (X n) (hX n) (Gn n) (hGnm n) CG (hGnb n) f hf Cf hfb
        s t hst k r hh
      rw [hMP n] at hsplit
      have e : ∫ w, f (X n t w) * ∏ i, hh i (X n (r i) w) ∂P n -
          ∫ w, f (X n s w) * ∏ i, hh i (X n (r i) w) ∂P n -
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n =
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn n u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n -
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n := by
        linarith
      rw [e]
      refine (time_integral_sub_le (P n) (X n) (hX n) (Gn n) (Gn m) (hGnm n) (hGnm m) CG (hGnb n)
        (hGnb m) _ (hHmX n) CH hCH0 (fun w => hHb _) s t hst').trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCH0
      set g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => |Gn n z.1 z.2 - Gn m z.1 z.2| with hg
      have hgm : Measurable g := ((hGnm n).sub (hGnm m)).abs
      have hle : eLpNorm (S.indicator g) (ENNReal.ofReal p) volume ≤
          eLpNorm (S.indicator (D n)) (ENNReal.ofReal p) volume +
            eLpNorm (S.indicator (D m)) (ENNReal.ofReal p) volume := by
        refine le_trans (eLpNorm_mono (g := S.indicator (D n) + S.indicator (D m)) fun z => ?_)
          (eLpNorm_add_le ((hDm n).indicator hSm).aestronglyMeasurable
            ((hDm m).indicator hSm).aestronglyMeasurable hp1)
        by_cases hz : z ∈ S
        · rw [Pi.add_apply, Set.indicator_of_mem hz, Set.indicator_of_mem hz, Set.indicator_of_mem hz,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
            abs_of_nonneg (a := D n z + D m z) (add_nonneg (abs_nonneg _) (abs_nonneg _))]
          show |Gn n z.1 z.2 - Gn m z.1 z.2| ≤ |Gn n z.1 z.2 - G z.1 z.2| + |Gn m z.1 z.2 - G z.1 z.2|
          calc |Gn n z.1 z.2 - Gn m z.1 z.2|
              = |(Gn n z.1 z.2 - G z.1 z.2) - (Gn m z.1 z.2 - G z.1 z.2)| := by ring_nf
            _ ≤ |Gn n z.1 z.2 - G z.1 z.2| + |Gn m z.1 z.2 - G z.1 z.2| := abs_sub _ _
        · simp [Set.indicator_of_notMem hz]
      have hsum_fin : eLpNorm (S.indicator (D n)) (ENNReal.ofReal p) volume +
          eLpNorm (S.indicator (D m)) (ENNReal.ofReal p) volume ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨hfin n, hfin m⟩
      have hgf : eLpNorm (S.indicator g) (ENNReal.ofReal p) volume ≠ ∞ :=
        ne_top_of_le_ne_top hsum_fin hle
      have hK := hKX n g (CG + CG) hgm (fun z => abs_nonneg _)
        (fun z => (abs_sub _ _).trans (add_le_add (le_trans (le_abs_self _) (by
          rw [abs_abs]; exact hGnb _ _ _)) (hGnb _ _ _))) hgf
      refine hK.trans (mul_le_mul_of_nonneg_left ?_ hC1)
      have := ENNReal.toReal_mono hsum_fin hle
      rwa [ENNReal.toReal_add (hfin n) (hfin m)] at this
    have hB : Tendsto (fun n => CH * C1 * (δ n + δ m)) atTop (𝓝 (CH * C1 * (0 + δ m))) :=
      (hδ0.add_const (δ m)).const_mul (CH * C1)
    rw [zero_add] at hB
    exact le_of_tendsto_of_tendsto' hlim.abs hB hbound
  have hsplitY := mp_integral_split Q Y hY G hGm CG hGb f hf Cf hfb s t hst k r hh
  have hfinal : ∀ m, |∫ w, (f (Y t w) - f (Y s w) - ∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) *
      ∏ i, hh i (Y (r i) w) ∂Q| ≤ CH * C1 * δ m + CH * e m := by
    intro m
    rw [hsplitY]
    have h2 := time_integral_sub_le Q Y hY (Gn m) G (hGnm m) hGm CG (hGnb m) hGb _ hHmY CH hCH0
      (fun w => hHb _) s t hst'
    calc _ = |(∫ w, f (Y t w) * ∏ i, hh i (Y (r i) w) ∂Q -
          ∫ w, f (Y s w) * ∏ i, hh i (Y (r i) w) ∂Q -
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q) +
          (∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q -
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q)| := by
          ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hstep m) h2)
  have hR : Tendsto (fun m => CH * C1 * δ m + CH * e m) atTop (𝓝 (CH * C1 * 0 + CH * 0)) :=
    (hδ0.const_mul _).add (he0.const_mul _)
  simp only [mul_zero, add_zero] at hR
  have := ge_of_tendsto' hR hfinal
  exact abs_nonpos_iff.mp this
lemma lp_tendsto (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (Gn : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGnm : ∀ n, Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Gn n p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (hGnb : ∀ n u x, |Gn n u x| ≤ CG)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hGK : ∀ u x, x ∉ K → G u x = 0) (hGnK : ∀ n u x, x ∉ K → Gn n u x = 0)
    (s t : ℝ) (hs : 0 ≤ s) (p : ℝ) (hp : 0 < p)
    (hae : ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))), 0 ≤ z.1 →
      Tendsto (fun n => Gn n z.1 z.2) atTop (𝓝 (G z.1 z.2))) :
    (∀ n, eLpNorm ((Icc s t ×ˢ univ).indicator
      (fun z => |Gn n z.1 z.2 - G z.1 z.2|)) (ENNReal.ofReal p) volume ≠ ∞) ∧
    Tendsto (fun n => eLpNorm ((Icc s t ×ˢ univ).indicator
      (fun z => |Gn n z.1 z.2 - G z.1 z.2|)) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc s t ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  set Bx : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc s t ×ˢ K with hBx
  have hBc : IsCompact Bx := isCompact_Icc.prod hK
  have hBm : MeasurableSet Bx := hBc.measurableSet
  have hBf : volume Bx ≠ ∞ := hBc.measure_lt_top.ne
  have hCG : 0 ≤ CG := le_trans (abs_nonneg _) (hGb 0 0)
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  set D : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun n z => |Gn n z.1 z.2 - G z.1 z.2| with hD
  have hDm' : ∀ n, Measurable (D n) := fun n => ((hGnm n).sub hGm).abs
  have hDle : ∀ n z, ‖S.indicator (D n) z‖ ≤ ‖Bx.indicator (fun _ => CG + CG) z‖ := by
    intro n z
    by_cases hzS : z ∈ S
    · by_cases hzK : z.2 ∈ K
      · have hzB : z ∈ Bx := ⟨hzS.1, hzK⟩
        rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzB, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_abs, abs_of_nonneg (a := CG + CG) (by linarith)]
        exact (abs_sub _ _).trans (add_le_add (hGnb _ _ _) (hGb _ _))
      · rw [Set.indicator_of_mem hzS]
        simp only [hD, hGnK n _ _ hzK, hGK _ _ hzK, sub_self, abs_zero, norm_zero]
        exact norm_nonneg _
    · rw [Set.indicator_of_notMem hzS, norm_zero]; exact norm_nonneg _
  have hfinB : eLpNorm (Bx.indicator fun _ => CG + CG) (ENNReal.ofReal p) volume ≠ ∞ := by
    rw [eLpNorm_indicator_const hBm hp0 ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hpt]; positivity) hBf)
  refine ⟨fun n => ne_top_of_le_ne_top hfinB (eLpNorm_mono (hDle n)), ?_⟩
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top, hpt]
  have hzero : (0 : ℝ≥0∞) = (∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), (0 : ℝ≥0∞)) ^ (1 / p) := by
    rw [lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
  rw [hzero]
  refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
  refine tendsto_lintegral_of_dominated_convergence
    (fun z => ‖Bx.indicator (fun _ => CG + CG) z‖ₑ ^ p) (fun n => ?_) (fun n => ?_) ?_ ?_
  · exact (((hDm' n).indicator hSm).enorm).pow_const _
  · refine ae_of_all _ fun z => ENNReal.rpow_le_rpow ?_ hp.le
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hDle n z)
  · have e : (fun z => ‖Bx.indicator (fun _ => CG + CG) z‖ₑ ^ p) =
        Bx.indicator (fun _ => ‖CG + CG‖ₑ ^ p) := by
      funext z
      by_cases hz : z ∈ Bx
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, enorm_zero,
          ENNReal.zero_rpow_of_pos hp]
    rw [e, lintegral_indicator_const hBm]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le enorm_ne_top) hBf
  · filter_upwards [hae] with z hz
    by_cases hzS : z ∈ S
    · simp only [Set.indicator_of_mem hzS]
      have h1 : Tendsto (fun n => D n z) atTop (𝓝 0) := by
        have := ((hz (le_trans hs hzS.1.1)).sub_const (G z.1 z.2)).abs
        simpa using this
      have h2 := (continuous_enorm.tendsto (0 : ℝ)).comp h1
      have h3 := (ENNReal.continuous_rpow_const (y := p)).tendsto _ |>.comp h2
      simp only [enorm_zero, ENNReal.zero_rpow_of_pos hp] at h3
      exact h3
    · simp only [Set.indicator_of_notMem hzS, enorm_zero, ENNReal.zero_rpow_of_pos hp]
      exact tendsto_const_nhds
end LevyEA
end
section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace LevyEA
variable {d : ℕ}
section occloc
variable {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
  (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
  (s t : ℝ) (V : Set (EuclideanSpace ℝ (Fin d)))
def KryLoc (p C1 ε : ℝ) : Prop :=
  ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
    (∀ z, z.2 ∉ V → g z = 0) →
    eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
    ∫ w, (∫ u in s..t, g (u, Y u.toNNReal w)) ∂Q ≤
      C1 * (eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal + ε
include hY in
lemma occ_open_le_loc (hst : s ≤ t) (p C1 ε : ℝ) (hp : 0 < p) (hC1 : 0 ≤ C1) (hε : 0 ≤ ε)
    (hKY : KryLoc Q Y s t V p C1 ε)
    (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) (hU : IsOpen U) (hUV : U ⊆ univ ×ˢ V)
    (hUf : volume U ≠ ∞) :
    occ Q Y s t U ≤ ENNReal.ofReal C1 * volume U ^ (1 / p) + ENNReal.ofReal ε := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hUp : eLpNorm (U.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal p) volume = volume U ^ (1 / p) := by
    rw [eLpNorm_indicator_const hU.measurableSet hp0 ENNReal.ofReal_ne_top, hpt]
    simp
  have hUpf : volume U ^ (1 / p) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hUf
  rw [hU.measure_eq_iSup_isCompact (occ Q Y s t)]
  refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
  obtain ⟨f, hf1, hf0, -, hf01⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKU)
  have hfV : ∀ z : ℝ × EuclideanSpace ℝ (Fin d), z.2 ∉ V → f z = 0 := by
    intro z hz
    refine hf0 (fun hzU => hz ?_)
    exact (hUV hzU).2
  have hfle : ∀ z, (Icc s t ×ˢ univ).indicator f z ≤ U.indicator (fun _ => (1 : ℝ)) z := by
    intro z
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz]
      by_cases hz' : z ∈ Icc s t ×ˢ univ
      · rw [Set.indicator_of_mem hz']; exact (hf01 z).2
      · rw [Set.indicator_of_notMem hz']; norm_num
    · rw [Set.indicator_of_notMem hz]
      by_cases hz' : z ∈ Icc s t ×ˢ univ
      · rw [Set.indicator_of_mem hz', hf0 hz]; rfl
      · rw [Set.indicator_of_notMem hz']
  have hnorm : eLpNorm ((Icc s t ×ˢ univ).indicator f) (ENNReal.ofReal p) volume ≤ volume U ^ (1 / p) := by
    rw [← hUp]
    refine eLpNorm_mono fun z => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun z _ => (hf01 z).1) z),
      abs_of_nonneg (Set.indicator_nonneg (fun z _ => zero_le_one) z)]
    exact hfle z
  have hfin : eLpNorm ((Icc s t ×ˢ univ).indicator f) (ENNReal.ofReal p) volume ≠ ∞ :=
    ne_top_of_le_ne_top hUpf hnorm
  have hbound := hKY f f.continuous (fun z => (hf01 z).1) (fun z => (hf01 z).2) hfV hfin
  have hfB : ∀ z, |f z| ≤ 1 := fun z => by rw [abs_of_nonneg (hf01 z).1]; exact (hf01 z).2
  have hocc := occ_integral Q Y hY s t hst f f.continuous.measurable 1 hfB
  have hfint : Integrable f (occ Q Y s t) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hfB z)
  calc occ Q Y s t K = ∫⁻ z, K.indicator 1 z ∂(occ Q Y s t) := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂(occ Q Y s t) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ K
        · rw [Set.indicator_of_mem hz, hf1 hz]; simp
        · rw [Set.indicator_of_notMem hz]; exact zero_le'
    _ = ENNReal.ofReal (∫ z, f z ∂(occ Q Y s t)) :=
        (ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ fun z => (hf01 z).1)).symm
    _ ≤ ENNReal.ofReal (C1 * (volume U ^ (1 / p)).toReal + ε) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hocc]
        refine hbound.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hC1) _)
        exact ENNReal.toReal_mono hUpf hnorm
    _ = ENNReal.ofReal C1 * volume U ^ (1 / p) + ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_add (by positivity) hε, ENNReal.ofReal_mul hC1, ENNReal.ofReal_toReal hUpf]
include hY in
lemma occ_null_loc (hst : s ≤ t) (p : ℝ) (hp : 0 < p) (hV : IsOpen V)
    (hKY : ∀ ε : ℝ, 0 < ε → ∃ C1 : ℝ, 0 ≤ C1 ∧ KryLoc Q Y s t V p C1 ε)
    (N : Set (ℝ × EuclideanSpace ℝ (Fin d))) (hN : volume N = 0) (hNV : N ⊆ univ ×ˢ V) :
    occ Q Y s t N = 0 := by
  by_contra hne
  have hpos : 0 < (occ Q Y s t N).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  set v := (occ Q Y s t N).toReal with hv
  obtain ⟨C1, hC1, hK⟩ := hKY (v / 4) (by positivity)
  set r : ℝ := v / (4 * (C1 + 1)) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨U, hNU, hUo, hUlt⟩ := Set.exists_isOpen_lt_of_lt N (ENNReal.ofReal (r ^ p))
    (by rw [hN]; exact ENNReal.ofReal_pos.mpr (by positivity))
  set U' := U ∩ univ ×ˢ V with hU'
  have hU'o : IsOpen U' := hUo.inter (isOpen_univ.prod hV)
  have hNU' : N ⊆ U' := fun z hz => ⟨hNU hz, hNV hz⟩
  have hU'lt : volume U' < ENNReal.ofReal (r ^ p) := lt_of_le_of_lt (measure_mono inter_subset_left) hUlt
  have hUf : volume U' ≠ ∞ := ne_top_of_lt hU'lt
  have h1 := occ_open_le_loc Q Y hY s t V hst p C1 (v / 4) hp hC1 (by positivity) hK U' hU'o
    inter_subset_right hUf
  have h2 : volume U' ^ (1 / p) ≤ ENNReal.ofReal r := by
    calc volume U' ^ (1 / p) ≤ ENNReal.ofReal (r ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hU'lt.le (by positivity)
      _ = ENNReal.ofReal r := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hr0.le,
            mul_one_div_cancel hp.ne', Real.rpow_one]
  have h3 : occ Q Y s t N ≤ ENNReal.ofReal (C1 * r + v / 4) := by
    calc occ Q Y s t N ≤ occ Q Y s t U' := measure_mono hNU'
      _ ≤ ENNReal.ofReal C1 * volume U' ^ (1 / p) + ENNReal.ofReal (v / 4) := h1
      _ ≤ ENNReal.ofReal C1 * ENNReal.ofReal r + ENNReal.ofReal (v / 4) := by gcongr
      _ = ENNReal.ofReal (C1 * r + v / 4) := by
          rw [← ENNReal.ofReal_mul hC1, ENNReal.ofReal_add (by positivity) (by positivity)]
  have h4 : v ≤ C1 * r + v / 4 := by
    rw [hv]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  have h5 : C1 * r ≤ v / 4 := by
    rw [hr, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith
include hY in
lemma ae_occ_loc (hst : s ≤ t) (p : ℝ) (hp : 0 < p) (hV : IsOpen V)
    (hKY : ∀ ε : ℝ, 0 < ε → ∃ C1 : ℝ, 0 ≤ C1 ∧ KryLoc Q Y s t V p C1 ε)
    (P : ℝ × EuclideanSpace ℝ (Fin d) → Prop) (hP : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ q ∂(Q.prod (volume.restrict (Ioc s t))), (occMap Y q).2 ∈ V → P (occMap Y q) := by
  rw [ae_iff] at hP ⊢
  set N := {z | ¬ P z}
  have hT := occ_null_loc Q Y hY s t V hst p hp hV hKY (toMeasurable volume N ∩ univ ×ˢ V)
    (measure_mono_null inter_subset_left (by rw [measure_toMeasurable]; exact hP)) inter_subset_right
  unfold occ at hT
  rw [Measure.map_apply (measurable_occMap Y hY)
    ((measurableSet_toMeasurable _ _).inter (MeasurableSet.univ.prod hV.measurableSet))] at hT
  refine measure_mono_null (fun q hq => ?_) hT
  have hq' : (occMap Y q).2 ∈ V ∧ ¬ P (occMap Y q) := _root_.not_imp.mp hq
  exact ⟨subset_toMeasurable volume N hq'.2, mem_univ _, hq'.1⟩
end occloc
end LevyEA
end
section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction
namespace LevyEA
variable {d : ℕ}
lemma mp_limit_loc {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (Gn : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGnm : ∀ n, Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Gn n p.1 p.2))
    (hGnc : ∀ n u, Continuous (Gn n u)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (hGnb : ∀ n u x, |Gn n u x| ≤ CG)
    (V : Set (EuclideanSpace ℝ (Fin d))) (hV : IsOpen V)
    (hsupp : ∀ n u x, x ∉ V → Gn n u x = G u x)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0)
    (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ)
    (hMP : ∀ n, ∫ w, (f (X n t w) - f (X n s w) -
        ∫ u in (s : ℝ)..(t : ℝ), Gn n u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n = 0)
    (p : ℝ) (hp : 1 ≤ p)
    (hKX : ∀ ε : ℝ, 0 < ε → ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ n (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ),
      Measurable g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ B) → (∀ z, z.2 ∉ V → g z = 0) →
      eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), g (u, X n u.toNNReal w)) ∂P n ≤
        C1 * (eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal + ε * B)
    (hfin : ∀ n, eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator
      (fun z => |Gn n z.1 z.2 - G z.1 z.2|)) (ENNReal.ofReal p) volume ≠ ∞)
    (hLp : Tendsto (fun n => eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator
      (fun z => |Gn n z.1 z.2 - G z.1 z.2|)) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hae : ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))), 0 ≤ z.1 →
      Tendsto (fun n => Gn n z.1 z.2) atTop (𝓝 (G z.1 z.2))) :
    ∫ w, (f (Y t w) - f (Y s w) - ∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) *
      ∏ i, hh i (Y (r i) w) ∂Q = 0 := by
  have hst' : (s : ℝ) ≤ t := hst
  have hs0 : (0 : ℝ) ≤ s := s.2
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc (s : ℝ) t ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hCG : 0 ≤ CG := le_trans (abs_nonneg _) (hGb 0 0)
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hHmX : ∀ n, Measurable (fun w => ∏ i, hh i (X n (r i) w)) := fun n =>
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp ((hX n).comp (measurable_const.prodMk measurable_id))
  have hHmY : Measurable (fun w => ∏ i, hh i (Y (r i) w)) :=
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp (hY.comp (measurable_const.prodMk measurable_id))
  set D : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun n z => |Gn n z.1 z.2 - G z.1 z.2| with hD
  have hDm : ∀ n, Measurable (D n) := fun n => ((hGnm n).sub hGm).abs
  have hDV : ∀ n z, z.2 ∉ V → D n z = 0 := fun n z hz => by
    simp only [hD, hsupp n z.1 z.2 hz, sub_self, abs_zero]
  set δ : ℕ → ℝ := fun n => (eLpNorm (S.indicator (D n)) (ENNReal.ofReal p) volume).toReal with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp
    rw [ENNReal.toReal_zero] at this
    exact this
  have hKY : ∀ ε : ℝ, 0 < ε → ∃ C1 : ℝ, 0 ≤ C1 ∧ KryLoc Q Y s t V p C1 ε := by
    intro ε hε
    obtain ⟨C1, hC1, hK⟩ := hKX ε hε
    refine ⟨C1, hC1, fun g hg hg0 hg1 hgV hgf => ?_⟩
    have hT := tendsto_time_integral P X hX Q Y hY hfdd (fun u x => g (u, x)) hg.measurable
      (fun u => hg.comp (continuous_const.prodMk continuous_id)) 1
      (fun u x => by rw [abs_of_nonneg (hg0 _)]; exact hg1 _) 0 Fin.elim0 (fun i => i.elim0) s t hst'
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hT
    have := le_of_tendsto' hT fun n => hK n g 1 hg.measurable hg0 hg1 hgV hgf
    simpa using this
  set ρ := Q.prod (volume.restrict (Ioc (s : ℝ) t)) with hρ
  set e : ℕ → ℝ := fun m => ∫ w, (∫ u in (s : ℝ)..(t : ℝ),
    |Gn m u (Y u.toNNReal w) - G u (Y u.toNNReal w)|) ∂Q with he
  have he_eq : ∀ m, e m = ∫ q, D m (occMap Y q) ∂ρ := by
    intro m
    have h1 := occ_integral Q Y hY s t hst' (D m) (hDm m) (CG + CG) (fun z => by
      simp only [hD, abs_abs]; exact (abs_sub _ _).trans (add_le_add (hGnb _ _ _) (hGb _ _)))
    show ∫ w, (∫ u in (s : ℝ)..(t : ℝ), D m (u, Y u.toNNReal w)) ∂Q = _
    rw [← h1]
    unfold occ
    rw [integral_map (measurable_occMap Y hY).aemeasurable (hDm m).aestronglyMeasurable]
  have he0 : Tendsto e atTop (𝓝 0) := by
    rw [show e = fun m => ∫ q, D m (occMap Y q) ∂ρ from funext he_eq]
    have hae' := ae_occ_loc Q Y hY s t V hst' p hp0 hV hKY _ hae
    rw [show (0 : ℝ) = ∫ q, (0 : ℝ) ∂ρ by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => CG + CG)
      (fun m => ((hDm m).comp (measurable_occMap Y hY)).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun q => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (add_le_add (hGnb _ _ _) (hGb _ _))
    · filter_upwards [hae', ae_snd_mem_Ioc Q s t] with q hq hq2
      by_cases hqV : (occMap Y q).2 ∈ V
      · have hconv := hq hqV (by simp only [occMap]; exact le_trans hs0 hq2.1.le)
        have := (hconv.sub_const (G (occMap Y q).1 (occMap Y q).2)).abs
        simpa using this
      · simp only [hDV _ _ hqV]
        exact tendsto_const_nhds
  have hstep : ∀ ε : ℝ, 0 < ε → ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ m,
      |∫ w, f (Y t w) * ∏ i, hh i (Y (r i) w) ∂Q -
      ∫ w, f (Y s w) * ∏ i, hh i (Y (r i) w) ∂Q -
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q| ≤
        CH * (C1 * δ m + ε * (CG + CG)) := by
    intro ε hε
    obtain ⟨C1, hC1, hK⟩ := hKX ε hε
    refine ⟨C1, hC1, fun m => ?_⟩
    have hlim := ((tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh t).sub
      (tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh s)).sub
      (tendsto_time_integral P X hX Q Y hY hfdd (Gn m) (hGnm m) (hGnc m) CG (hGnb m) k r hh s t hst')
    have hbound : ∀ n, |∫ w, f (X n t w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, f (X n s w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n| ≤
          CH * (C1 * (δ n + δ m) + ε * (CG + CG)) := by
      intro n
      have hsplit := mp_integral_split (P n) (X n) (hX n) (Gn n) (hGnm n) CG (hGnb n) f hf Cf hfb
        s t hst k r hh
      rw [hMP n] at hsplit
      have e : ∫ w, f (X n t w) * ∏ i, hh i (X n (r i) w) ∂P n -
          ∫ w, f (X n s w) * ∏ i, hh i (X n (r i) w) ∂P n -
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n =
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn n u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n -
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n := by
        linarith
      rw [e]
      refine (time_integral_sub_le (P n) (X n) (hX n) (Gn n) (Gn m) (hGnm n) (hGnm m) CG (hGnb n)
        (hGnb m) _ (hHmX n) CH hCH0 (fun w => hHb _) s t hst').trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hCH0
      set g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => |Gn n z.1 z.2 - Gn m z.1 z.2| with hg
      have hgm : Measurable g := ((hGnm n).sub (hGnm m)).abs
      have hgV : ∀ z : ℝ × EuclideanSpace ℝ (Fin d), z.2 ∉ V → g z = 0 := fun z hz => by
        simp only [hg, hsupp n z.1 z.2 hz, hsupp m z.1 z.2 hz, sub_self, abs_zero]
      have hle : eLpNorm (S.indicator g) (ENNReal.ofReal p) volume ≤
          eLpNorm (S.indicator (D n)) (ENNReal.ofReal p) volume +
            eLpNorm (S.indicator (D m)) (ENNReal.ofReal p) volume := by
        refine le_trans (eLpNorm_mono (g := S.indicator (D n) + S.indicator (D m)) fun z => ?_)
          (eLpNorm_add_le ((hDm n).indicator hSm).aestronglyMeasurable
            ((hDm m).indicator hSm).aestronglyMeasurable hp1)
        by_cases hz : z ∈ S
        · rw [Pi.add_apply, Set.indicator_of_mem hz, Set.indicator_of_mem hz, Set.indicator_of_mem hz,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
            abs_of_nonneg (a := D n z + D m z) (add_nonneg (abs_nonneg _) (abs_nonneg _))]
          show |Gn n z.1 z.2 - Gn m z.1 z.2| ≤ |Gn n z.1 z.2 - G z.1 z.2| + |Gn m z.1 z.2 - G z.1 z.2|
          calc |Gn n z.1 z.2 - Gn m z.1 z.2|
              = |(Gn n z.1 z.2 - G z.1 z.2) - (Gn m z.1 z.2 - G z.1 z.2)| := by ring_nf
            _ ≤ |Gn n z.1 z.2 - G z.1 z.2| + |Gn m z.1 z.2 - G z.1 z.2| := abs_sub _ _
        · simp [Set.indicator_of_notMem hz]
      have hsum_fin : eLpNorm (S.indicator (D n)) (ENNReal.ofReal p) volume +
          eLpNorm (S.indicator (D m)) (ENNReal.ofReal p) volume ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨hfin n, hfin m⟩
      have hgf : eLpNorm (S.indicator g) (ENNReal.ofReal p) volume ≠ ∞ :=
        ne_top_of_le_ne_top hsum_fin hle
      have hK' := hK n g (CG + CG) hgm (fun z => abs_nonneg _)
        (fun z => (abs_sub _ _).trans (add_le_add (le_trans (le_abs_self _) (by
          rw [abs_abs]; exact hGnb _ _ _)) (hGnb _ _ _))) hgV hgf
      refine hK'.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hC1) _)
      have := ENNReal.toReal_mono hsum_fin hle
      rwa [ENNReal.toReal_add (hfin n) (hfin m)] at this
    have hB : Tendsto (fun n => CH * (C1 * (δ n + δ m) + ε * (CG + CG))) atTop
        (𝓝 (CH * (C1 * (0 + δ m) + ε * (CG + CG)))) :=
      (((hδ0.add_const (δ m)).const_mul C1).add_const _).const_mul CH
    rw [zero_add] at hB
    exact le_of_tendsto_of_tendsto' hlim.abs hB hbound
  have hsplitY := mp_integral_split Q Y hY G hGm CG hGb f hf Cf hfb s t hst k r hh
  set Φ := ∫ w, (f (Y t w) - f (Y s w) - ∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) *
      ∏ i, hh i (Y (r i) w) ∂Q with hΦ
  have hfinal : ∀ ε : ℝ, 0 < ε → |Φ| ≤ CH * (ε * (CG + CG)) := by
    intro ε hε
    obtain ⟨C1, hC1, hstepε⟩ := hstep ε hε
    have hm : ∀ m, |Φ| ≤ CH * (C1 * δ m + ε * (CG + CG)) + CH * e m := by
      intro m
      rw [hsplitY]
      have h2 := time_integral_sub_le Q Y hY (Gn m) G (hGnm m) hGm CG (hGnb m) hGb _ hHmY CH hCH0
        (fun w => hHb _) s t hst'
      calc _ = |(∫ w, f (Y t w) * ∏ i, hh i (Y (r i) w) ∂Q -
            ∫ w, f (Y s w) * ∏ i, hh i (Y (r i) w) ∂Q -
            ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q) +
            (∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q -
            ∫ w, (∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q)| := by
            ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hstepε m) h2)
    have hR : Tendsto (fun m => CH * (C1 * δ m + ε * (CG + CG)) + CH * e m) atTop
        (𝓝 (CH * (C1 * 0 + ε * (CG + CG)) + CH * 0)) :=
      ((((hδ0.const_mul C1).add_const _).const_mul CH).add (he0.const_mul CH))
    simp only [mul_zero, zero_add, add_zero] at hR
    exact ge_of_tendsto' hR hm
  have h0 : |Φ| ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hc : 0 < CH * (CG + CG) + 1 := by positivity
    have := hfinal (η / (CH * (CG + CG) + 1)) (by positivity)
    have h3 : CH * (η / (CH * (CG + CG) + 1) * (CG + CG)) ≤ η := by
      rw [show CH * (η / (CH * (CG + CG) + 1) * (CG + CG)) = η * (CH * (CG + CG) / (CH * (CG + CG) + 1))
        by ring]
      have : CH * (CG + CG) / (CH * (CG + CG) + 1) ≤ 1 := by
        rw [div_le_one hc]; linarith
      nlinarith
    linarith
  exact abs_nonpos_iff.mp h0
end LevyEA
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff
namespace LevyRC
variable {d : ℕ}
noncomputable def wt (y : EuclideanSpace ℝ (Fin d)) : ℝ := ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)
lemma wt_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ wt y := by unfold wt; positivity
noncomputable abbrev eb (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
noncomputable def p2 (u : EuclideanSpace ℝ (Fin d) → ℝ) (x v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ u y w) x v
structure C2Bnd (u : EuclideanSpace ℝ (Fin d) → ℝ) (A0 A1 A2 : ℝ) : Prop where
  cd : ContDiff ℝ 2 u
  b0 : ∀ x, |u x| ≤ A0
  b1 : ∀ x, ‖fderiv ℝ u x‖ ≤ A1
  b2 : ∀ x i j, |p2 u x (eb i) (eb j)| ≤ A2
  a2 : 0 ≤ A2
lemma diff_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) : Differentiable ℝ u :=
  hu.differentiable (by norm_num)
lemma diff1_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (fderiv ℝ u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
lemma diffw_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (w : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun y => fderiv ℝ u y w) :=
  fun y => ((diff1_of_c2 hu) y).clm_apply (differentiableAt_const w)
lemma vec_expand (v : EuclideanSpace ℝ (Fin d)) : v = ∑ i, v i • eb i := by
  ext k; simp [eb, Pi.single_apply]
lemma d2_expand {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (x v w : EuclideanSpace ℝ (Fin d)) :
    p2 u x v w = ∑ i, ∑ j, v i * w j * p2 u x (eb i) (eb j) := by
  have hw : (fun y => fderiv ℝ u y w) = fun y => ∑ j, w j * fderiv ℝ u y (eb j) := by
    ext y
    conv_lhs => rw [vec_expand w]
    simp [map_sum, map_smul]
  have h1 : fderiv ℝ (fun y => ∑ j, w j * fderiv ℝ u y (eb j)) x =
      ∑ j, w j • fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x := by
    rw [fderiv_fun_sum (fun j _ => ((diffw_of_c2 hu (eb j)) x).const_mul (w j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_mul ((diffw_of_c2 hu (eb j)) x)]
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x v =
      ∑ i, v i * fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x (eb i) := by
    intro j
    conv_lhs => rw [vec_expand v]
    simp [map_sum, map_smul]
  unfold p2
  rw [hw, h1]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
lemma sum_abs_le (v : EuclideanSpace ℝ (Fin d)) : ∑ i, |v i| ≤ d * ‖v‖ := by
  calc ∑ i, |v i| ≤ ∑ _i : Fin d, ‖v‖ := Finset.sum_le_sum fun i _ => by
        have := PiLp.norm_apply_le v i; rwa [Real.norm_eq_abs] at this
    _ = _ := by simp
namespace C2Bnd
variable {u : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ}
lemma diff (h : C2Bnd u A0 A1 A2) : Differentiable ℝ u := diff_of_c2 h.cd
lemma A0_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ A0 := (abs_nonneg _).trans (h.b0 0)
lemma A1_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ A1 := (norm_nonneg _).trans (h.b1 0)
lemma p2_bound (h : C2Bnd u A0 A1 A2) (x v w : EuclideanSpace ℝ (Fin d)) :
    |p2 u x v w| ≤ (d : ℝ) ^ 2 * A2 * ‖v‖ * ‖w‖ := by
  rw [d2_expand h.cd]
  have hA2 : ∀ i j, 0 ≤ A2 := fun i j => (abs_nonneg _).trans (h.b2 0 i j)
  calc |∑ i, ∑ j, v i * w j * p2 u x (eb i) (eb j)| ≤ ∑ i, ∑ j, |v i| * |w j| * A2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (h.b2 x i j) (by positivity)
    _ = (∑ i, |v i|) * (∑ j, |w j|) * A2 := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (d * ‖v‖) * (d * ‖w‖) * A2 := by
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd; simp
        · have := hA2 ⟨0, hd⟩ ⟨0, hd⟩
          refine mul_le_mul_of_nonneg_right (mul_le_mul (sum_abs_le v) (sum_abs_le w)
            (Finset.sum_nonneg fun i _ => abs_nonneg _) (by positivity)) this
    _ = _ := by ring
lemma A2'_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ (d : ℝ) ^ 2 * A2 := by
  have := h.a2; positivity
lemma taylor (h : C2Bnd u A0 A1 A2) (x y : EuclideanSpace ℝ (Fin d)) :
    |u (x + y) - u x - fderiv ℝ u x y| ≤ (d : ℝ) ^ 2 * A2 * ‖y‖ ^ 2 := by
  set K := (d : ℝ) ^ 2 * A2 * ‖y‖ ^ 2
  have hK : 0 ≤ K := mul_nonneg h.A2'_nonneg (sq_nonneg _)
  have du := h.diff
  have dq := diffw_of_c2 h.cd y
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • y) y s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const y).const_add x
  have hψ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + s • y)) (fderiv ℝ u (x + s • y) y) s :=
    fun s => (du (x + s • y)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hψ1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • y) y) (p2 u (x + s • y) y y) s :=
    fun s => by
      have := (dq (x + s • y)).hasFDerivAt.comp_hasDerivAt s (hline s)
      unfold p2; exact this
  have hb : ∀ s : ℝ, ‖p2 u (x + s • y) y y‖ ≤ K := fun s => by
    rw [Real.norm_eq_abs]; have := h.p2_bound (x + s • y) y y
    calc _ ≤ (d : ℝ) ^ 2 * A2 * ‖y‖ * ‖y‖ := this
      _ = K := by ring
  have step1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (x + s • y) y - fderiv ℝ u (x + (0 : ℝ) • y) y‖ ≤ K * (s - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hψ1 s).hasDerivWithinAt)
      (fun s _ => hb s)
  have hF : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + s • y) - s * fderiv ℝ u x y)
      (fderiv ℝ u (x + s • y) y - fderiv ℝ u x y) s := fun s => by
    have := (hψ s).fun_sub ((hasDerivAt_id s).mul_const (fderiv ℝ u x y))
    simpa using this
  have step2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => u (x + s • y) - s * fderiv ℝ u x y) (C := K)
    (fun s _ => (hF s).hasDerivWithinAt) (fun s hs => by
      have := step1 s (Set.Ico_subset_Icc_self hs)
      simp only [zero_smul, add_zero, sub_zero] at this
      calc _ ≤ K * s := this
        _ ≤ K * 1 := mul_le_mul_of_nonneg_left hs.2.le hK
        _ = K := mul_one K) 1 (by simp)
  simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero, mul_one] at step2
  rw [Real.norm_eq_abs] at step2
  calc _ = |u (x + y) - fderiv ℝ u x y - u x| := by ring_nf
    _ ≤ K := step2
lemma jump_bound (h : C2Bnd u A0 A1 A2) (x y : EuclideanSpace ℝ (Fin d)) :
    |u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| ≤
      (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * wt y := by
  have hA0 := h.A0_nonneg; have hA1 := h.A1_nonneg; have hA2 := h.A2'_nonneg
  have hd : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hDy : |fderiv ℝ u x y| ≤ A1 * ‖y‖ := by
    rw [← Real.norm_eq_abs]; exact ((fderiv ℝ u x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (h.b1 x) (norm_nonneg _))
  have hr := norm_nonneg y
  unfold wt
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · have e : u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2) =
        (u (x + y) - u x - fderiv ℝ u x y) + fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      field_simp; ring
    rw [e]
    have t1 := h.taylor x y
    have hw : ‖y‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      have hr2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith
      rw [mul_div_assoc', le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg ‖y‖)]
    have hw0 : 0 ≤ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by positivity
    have t2 : |fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))| ≤ A1 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_right (hDy.trans (by nlinarith)) hw0
    calc _ ≤ |u (x + y) - u x - fderiv ℝ u x y| + |fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))| :=
          abs_add_le _ _
      _ ≤ (d : ℝ) ^ 2 * A2 * (2 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))) + A1 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
          gcongr
          exact t1.trans (mul_le_mul_of_nonneg_left hw hA2)
      _ ≤ _ := by nlinarith
  · have hw : (1 : ℝ) / 2 ≤ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) hd]; nlinarith
    have t3 : |fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| ≤ A1 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      nlinarith [sq_nonneg (‖y‖ - 1)]
    calc _ ≤ |u (x + y)| + |u x| + |fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| := by
          have := abs_sub (u (x + y) - u x) (fderiv ℝ u x y / (1 + ‖y‖ ^ 2))
          have := abs_sub (u (x + y)) (u x)
          linarith
      _ ≤ A0 + A0 + A1 := by gcongr <;> [exact h.b0 _; exact h.b0 _]
      _ ≤ _ := by nlinarith
end C2Bnd
end LevyRC
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff
namespace LevyRC
variable {d : ℕ}
lemma C2Bnd_of_cs {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ A0 A1 A2, C2Bnd f A0 A1 A2 := by
  obtain ⟨B0, hB0⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨B1, hB1⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  have hij : ∀ i j : Fin d, ∃ B, ∀ x, ‖p2 f x (eb i) (eb j)‖ ≤ B := fun i j => by
    have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (eb j)) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hc : Continuous (fun x => p2 f x (eb i) (eb j)) :=
      (hq.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs : HasCompactSupport (fun x => p2 f x (eb i) (eb j)) :=
      (hfc.fderiv_apply (𝕜 := ℝ) (eb j)).fderiv_apply (𝕜 := ℝ) (eb i)
    exact hs.exists_bound_of_continuous hc
  choose B hB using hij
  refine ⟨B0, B1, ∑ i, ∑ j, max (B i j) 0, ⟨hf.of_le (by norm_cast), fun x => ?_, fun x => hB1 x,
    fun x i j => ?_, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _⟩⟩
  · rw [← Real.norm_eq_abs]; exact hB0 x
  · rw [← Real.norm_eq_abs]
    refine (hB i j x).trans ((le_max_left _ (0:ℝ)).trans ?_)
    calc max (B i j) 0 ≤ ∑ j', max (B i j') 0 :=
          Finset.single_le_sum (f := fun j' => max (B i j') 0) (fun j' _ => le_max_right _ _) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', max (B i' j') 0 := Finset.single_le_sum (f := fun i' => ∑ j', max (B i' j') 0)
          (fun i' _ => Finset.sum_nonneg fun j' _ => le_max_right _ _) (Finset.mem_univ i)
noncomputable def Lop
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  EthierKurtz.levyTypeOperator a b ν f z.1 z.2
noncomputable def jint (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2)
lemma coord_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |(L (EuclideanSpace.single j 1)) i| ≤ ‖L‖ := by
  have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j 1)) i
  have h2 := L.le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h1.trans h2
section
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
lemma Lop_bound_C2 {M Mν : ℝ} (hM : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hMν : ∀ z, |∫ y in Set.univ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ Mν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (h : C2Bnd f A0 A1 A2) :
    ∀ z, |Lop a b ν f z| ≤ (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) + A1 * M +
      (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * Mν := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0)).1
  have hMν0 : 0 ≤ Mν := (abs_nonneg _).trans (hMν (0, 0))
  have hA1 := h.A1_nonneg
  have hA2 := h.a2
  set Cj := 4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)
  have hCj : 0 ≤ Cj := by have := h.A0_nonneg; positivity
  intro z
  unfold Lop EthierKurtz.levyTypeOperator EthierKurtz.diffusionOperator
  have hjump : |∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2))| ≤ Cj * Mν := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hfinite (z.1, z.2)).const_mul Cj)
      (ae_of_all _ fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; have := h.jump_bound z.2 y; unfold wt at this; exact this
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hCj
      have := hMν (z.1, z.2); rw [setIntegral_univ] at this; exact (le_abs_self _).trans this
  have hdiff : |(1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a (z.1, z.2) (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1))|
      ≤ (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul ((coord_le _ i j).trans (hM _).1) (h.b2 z.2 i j) (abs_nonneg _) hM0
  have hdrift : |fderiv ℝ f z.2 (b (z.1, z.2))| ≤ A1 * M := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f z.2).le_opNorm _).trans (mul_le_mul (h.b1 _) (hM _).2 (norm_nonneg _) hA1)
  calc _ ≤ |(1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a (z.1, z.2) (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1))|
        + |fderiv ℝ f z.2 (b (z.1, z.2))|
        + |∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2))| := by
          refine (abs_add_le _ _).trans ?_; gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith
lemma Lop_bound (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ z, |Lop a b ν f z| ≤ C := by
  obtain ⟨M, hM⟩ := hbounded
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  obtain ⟨A0, A1, A2, h⟩ := C2Bnd_of_cs hf hfc
  have hb := Lop_bound_C2 (a := a) (b := b) hM hfinite hMν h
  exact ⟨_, (abs_nonneg _).trans (hb (0, 0)), hb⟩
noncomputable def wk (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (ν z).withDensity (fun y => ((wt y).toNNReal : ℝ≥0∞))
lemma wk_apply (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    wk ν z s = ENNReal.ofReal (∫ y in s, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) := by
  rw [wk, withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal (hfinite z).integrableOn
    (ae_of_all _ fun y => by positivity)]
  rfl
lemma measurable_Lop (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Measurable (Lop a b ν f) := by
  let κ : ProbabilityTheory.Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    ⟨wk ν, Measure.measurable_of_measurable_coe _ fun s hs => by
      simp_rw [wk_apply hfinite _ hs]
      exact ENNReal.measurable_ofReal.comp (hsetwise s hs).1.measurable⟩
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  have : ProbabilityTheory.IsFiniteKernel κ := ⟨⟨ENNReal.ofReal Mν, ENNReal.ofReal_lt_top, fun z => by
    show wk ν z Set.univ ≤ _
    rw [wk_apply hfinite z MeasurableSet.univ]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hMν z))⟩⟩
  have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  set φ : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => jint f p.1.2 p.2 / wt p.2
  have hφ : StronglyMeasurable φ := by
    refine Measurable.stronglyMeasurable ?_
    refine Measurable.div ?_ ?_
    · unfold jint
      refine Continuous.measurable ?_
      refine ((hf.continuous.comp (by fun_prop)).sub (hf.continuous.comp (by fun_prop))).sub ?_
      refine Continuous.div ?_ (by fun_prop) (fun p => by positivity)
      exact (hD1.comp (by fun_prop)).clm_apply (by fun_prop)
    · unfold wt; exact Continuous.measurable (Continuous.div (by fun_prop) (by fun_prop) (fun p => by positivity))
  have hJ : Measurable (fun z => ∫ y, φ (z, y) ∂(κ z)) :=
    (hφ.integral_kernel_prod_right').measurable
  have hJeq : ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), ∫ y, φ (z, y) ∂(κ z) =
      ∫ y, (f (z.2 + y) - f z.2 - fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ∂(ν (z.1, z.2)) := by
    intro z
    show ∫ y, φ (z, y) ∂(wk ν z) = _
    rw [wk, integral_withDensity_eq_integral_smul (by unfold wt; fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [φ, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (wt_nonneg y)]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [jint]
    · have : wt y ≠ 0 := by unfold wt; positivity
      unfold jint
      field_simp
  have hcoord : ∀ i j : Fin d, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      (a z (EuclideanSpace.single j 1)) i) := by
    intro i j
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    exact hc.measurable.comp ha
  have hD2 : ∀ v w, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun y => fderiv ℝ f y v) z.2 w) := by
    intro v w
    have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp measurable_snd
  have hDb : Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fderiv ℝ f z.2 (b z)) := by
    have hc : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) =>
        p.1 p.2) := by fun_prop
    exact hc.measurable.comp ((hD1.measurable.comp measurable_snd).prodMk hb)
  have e : Lop a b ν f = fun z => (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a z (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1)) +
      fderiv ℝ f z.2 (b z) + ∫ y, φ (z, y) ∂(κ z) := by
    funext z
    rw [hJeq]; rfl
  rw [e]
  refine ((measurable_const.mul ?_).add hDb).add hJ
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (hcoord i j).mul (hD2 _ _)
end
end LevyRC
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology
open scoped NNReal ENNReal ContDiff
namespace LevyEA
open LevyRC
variable {d : ℕ}
section setwise
variable {Z : Type*} [TopologicalSpace Z] {ν : Z → Measure (EuclideanSpace ℝ (Fin d))}
lemma floor_mem_Icc (x K : ℝ) (hx : |x| ≤ K) :
    ⌊x⌋ ∈ Finset.Icc (-(⌈K⌉ + 1)) (⌈K⌉ + 1) := by
  rw [Finset.mem_Icc]
  have h1 := Int.lt_floor_add_one x
  have h2 := Int.floor_le x
  have h3 := Int.le_ceil K
  have hx' := abs_le.mp hx
  constructor
  · have : (-(⌈K⌉ + 1) : ℝ) < (⌊x⌋ : ℝ) + 1 := by push_cast; linarith
    exact_mod_cast (show (-(⌈K⌉ + 1) : ℤ) < ⌊x⌋ + 1 by exact_mod_cast this) |> Int.lt_add_one_iff.mp
  · have : (⌊x⌋ : ℝ) ≤ (⌈K⌉ + 1 : ℤ) := by push_cast; linarith
    exact_mod_cast this
lemma continuous_wint
    (hfin : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hset : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)))
    (Mν : ℝ) (hMν : ∀ z, ∫ y, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) ≤ Mν)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) {K : ℝ} (hK : ∀ y, |φ y| ≤ K) :
    Continuous (fun z => ∫ y, φ y * wt y ∂(ν z)) := by
  have hw : ∀ z, Integrable (wt : EuclideanSpace ℝ (Fin d) → ℝ) (ν z) := hfin
  have hwm : Measurable (wt : EuclideanSpace ℝ (Fin d) → ℝ) := by
    unfold wt; exact Continuous.measurable (Continuous.div (by fun_prop) (by fun_prop) (fun p => by positivity))
  set c : ℕ → ℝ := fun k => (k : ℝ) + 1 with hc
  have hc0 : ∀ k, 0 < c k := fun k => by positivity
  set N : ℕ → ℤ := fun k => ⌈c k * K⌉ + 1 with hN
  set A : ℕ → ℤ → Set (EuclideanSpace ℝ (Fin d)) := fun k j => {y | ⌊c k * φ y⌋ = j} with hA
  have hAm : ∀ k j, MeasurableSet (A k j) := fun k j =>
    (Int.measurable_floor.comp (measurable_const.mul hφ)) (measurableSet_singleton j)
  set F : ℕ → Z → ℝ := fun k z => ∑ j ∈ Finset.Icc (-(N k)) (N k),
    ((j : ℝ) / c k) * ∫ y in A k j, wt y ∂(ν z) with hF
  have hFc : ∀ k, Continuous (F k) := fun k =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (hset _ (hAm k j))
  have hFeq : ∀ k z, F k z = ∫ y, ((⌊c k * φ y⌋ : ℝ) / c k) * wt y ∂(ν z) := by
    intro k z
    have hpt : ∀ y, ((⌊c k * φ y⌋ : ℝ) / c k) * wt y =
        ∑ j ∈ Finset.Icc (-(N k)) (N k), ((j : ℝ) / c k) * (A k j).indicator wt y := by
      intro y
      have hmem : ⌊c k * φ y⌋ ∈ Finset.Icc (-(N k)) (N k) := by
        refine floor_mem_Icc _ _ ?_
        rw [abs_mul, abs_of_pos (hc0 k)]
        exact mul_le_mul_of_nonneg_left (hK y) (hc0 k).le
      rw [Finset.sum_eq_single ⌊c k * φ y⌋]
      · rw [Set.indicator_of_mem (show y ∈ A k ⌊c k * φ y⌋ from rfl)]
      · intro j _ hj
        rw [Set.indicator_of_notMem (show y ∉ A k j from fun h => hj h.symm), mul_zero]
      · intro h; exact absurd hmem h
    simp_rw [hpt]
    rw [integral_finset_sum _ (fun j _ => ((hw z).indicator (hAm k j)).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_indicator (hAm k j)]
  have hbd : ∀ k z, |∫ y, φ y * wt y ∂(ν z) - F k z| ≤ Mν / c k := by
    intro k z
    rw [hFeq]
    have hi1 : Integrable (fun y => φ y * wt y) (ν z) :=
      (hw z).bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hK y)
    have hφk : Measurable (fun y => ((⌊c k * φ y⌋ : ℝ) / c k)) :=
      Measurable.div_const (Measurable.comp (measurable_from_top (f := fun j : ℤ => (j : ℝ)))
        (Int.measurable_floor.comp (measurable_const.mul hφ))) _
    have hi2 : Integrable (fun y => ((⌊c k * φ y⌋ : ℝ) / c k) * wt y) (ν z) := by
      refine (hw z).bdd_mul (c := K + 1) hφk.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      have hmem := floor_mem_Icc (c k * φ y) (c k * K) (by
        rw [abs_mul, abs_of_pos (hc0 k)]; exact mul_le_mul_of_nonneg_left (hK y) (hc0 k).le)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hc0 k), div_le_iff₀ (hc0 k)]
      have h1 := Int.floor_le (c k * φ y)
      have h2 := Int.lt_floor_add_one (c k * φ y)
      have h3 := abs_le.mp (hK y)
      have hck : 1 ≤ c k := by simp [hc]
      rw [abs_le]; constructor <;> nlinarith [hc0 k]
    rw [← integral_sub hi1 hi2]
    have hle : ∀ y, |φ y * wt y - ((⌊c k * φ y⌋ : ℝ) / c k) * wt y| ≤ (1 / c k) * wt y := by
      intro y
      rw [← sub_mul, abs_mul, abs_of_nonneg (wt_nonneg y)]
      refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg y)
      have h1 := Int.floor_le (c k * φ y)
      have h2 := Int.lt_floor_add_one (c k * φ y)
      have e : φ y - (⌊c k * φ y⌋ : ℝ) / c k = (c k * φ y - ⌊c k * φ y⌋) / c k := by
        rw [sub_div, mul_div_cancel_left₀ _ (hc0 k).ne']
      rw [e, abs_div, abs_of_pos (hc0 k), div_le_div_iff_of_pos_right (hc0 k), abs_le]
      constructor <;> linarith
    calc |∫ y, (φ y * wt y - ((⌊c k * φ y⌋ : ℝ) / c k) * wt y) ∂(ν z)|
        ≤ ∫ y, (1 / c k) * wt y ∂(ν z) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le ((hw z).const_mul _)
            (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hle y)
      _ = (1 / c k) * ∫ y, wt y ∂(ν z) := integral_const_mul _ _
      _ ≤ (1 / c k) * Mν := mul_le_mul_of_nonneg_left (hMν z) (by positivity)
      _ = Mν / c k := by ring
  refine TendstoUniformly.continuous (F := F) (p := atTop) ?_ (Frequently.of_forall hFc)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨k0, hk0⟩ := exists_nat_gt (Mν / ε)
  filter_upwards [eventually_ge_atTop k0] with k hk z
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hbd k z) ?_
  rw [div_lt_iff₀ (hc0 k)]
  have : Mν < ε * k0 := by rwa [div_lt_iff₀ hε, mul_comm] at hk0
  have : (k0 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [hc]; nlinarith
end setwise
section shift
lemma lip_cs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin d) → F}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x x', ‖g x - g x'‖ ≤ L * ‖x - x'‖ := by
  obtain ⟨L, hL⟩ := (hgc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hg.continuous_fderiv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hlip : LipschitzWith L.toNNReal g :=
    lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by simp)) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hL0]; exact hL x
  refine ⟨L, hL0, fun x x' => ?_⟩
  have := hlip.dist_le_mul x x'
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0] at this
noncomputable def shiftD (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ := f (u + δ) - f u
lemma fderiv_shiftD {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (δ u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (shiftD f δ) u = fderiv ℝ f (u + δ) - fderiv ℝ f u := by
  have h1 : DifferentiableAt ℝ (fun u => f (u + δ)) u :=
    (hf (u + δ)).comp u ((differentiableAt_id).add_const δ)
  rw [show shiftD f δ = fun u => f (u + δ) - f u from rfl, fderiv_fun_sub h1 (hf u), fderiv_comp_add_right]
lemma shiftD_C2Bnd {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, C2Bnd (shiftD f δ) (C * ‖δ‖) (C * ‖δ‖) (C * ‖δ‖) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  obtain ⟨L0, hL0, h0⟩ := lip_cs hf hfc
  have hDf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  obtain ⟨L1, hL1, h1⟩ := lip_cs hDf (hfc.fderiv (𝕜 := ℝ))
  have hq : ∀ i j : Fin d, ∃ L, 0 ≤ L ∧ ∀ x x', |p2 f x (eb i) (eb j) - p2 f x' (eb i) (eb j)| ≤ L * ‖x - x'‖ := by
    intro i j
    have hqj : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (eb j)) := hDf.clm_apply contDiff_const
    have hc : ContDiff ℝ ∞ (fun x => p2 f x (eb i) (eb j)) :=
      (hqj.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hs : HasCompactSupport (fun x => p2 f x (eb i) (eb j)) :=
      (hfc.fderiv_apply (𝕜 := ℝ) (eb j)).fderiv_apply (𝕜 := ℝ) (eb i)
    obtain ⟨L, hL, hl⟩ := lip_cs hc hs
    exact ⟨L, hL, fun x x' => by rw [← Real.norm_eq_abs]; exact hl x x'⟩
  choose L2 hL2 hl2 using hq
  set C := L0 + L1 + ∑ i, ∑ j, L2 i j with hC
  have hS : 0 ≤ ∑ i, ∑ j, L2 i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hL2 i j
  have hL2le : ∀ i j, L2 i j ≤ C := by
    intro i j
    have : L2 i j ≤ ∑ i, ∑ j, L2 i j :=
      (Finset.single_le_sum (f := fun j' => L2 i j') (fun j' _ => hL2 i j') (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', L2 i' j') (fun i' _ => Finset.sum_nonneg fun j' _ => hL2 i' j')
          (Finset.mem_univ i))
    linarith
  refine ⟨C, by positivity, fun δ => ⟨?_, fun x => ?_, fun x => ?_, fun x i j => ?_, by positivity⟩⟩
  · exact ((hf.of_le (by norm_cast)).comp (contDiff_id.add contDiff_const)).sub (hf.of_le (by norm_cast))
  · have := h0 (x + δ) x
    rw [add_sub_cancel_left] at this
    rw [← Real.norm_eq_abs]
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rw [fderiv_shiftD hdf]
    have := h1 (x + δ) x
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · have hw : (fun y => fderiv ℝ (shiftD f δ) y (eb j)) =
        fun y => fderiv ℝ f (y + δ) (eb j) - fderiv ℝ f y (eb j) := by
      funext y; rw [fderiv_shiftD hdf]; rfl
    have hqd : Differentiable ℝ (fun z => fderiv ℝ f z (eb j)) :=
      (hDf.clm_apply contDiff_const).differentiable (by simp)
    have hp : p2 (shiftD f δ) x (eb i) (eb j) = p2 f (x + δ) (eb i) (eb j) - p2 f x (eb i) (eb j) := by
      unfold p2
      rw [hw]
      have h1' : DifferentiableAt ℝ (fun y => fderiv ℝ f (y + δ) (eb j)) x :=
        (hqd (x + δ)).comp x ((differentiableAt_id).add_const δ)
      rw [fderiv_fun_sub h1' (hqd x)]
      have hca : fderiv ℝ (fun x => (fderiv ℝ f (x + δ)) (eb j)) x =
          fderiv ℝ (fun z => (fderiv ℝ f z) (eb j)) (x + δ) :=
        fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => fderiv ℝ f z (eb j)) δ
      erw [hca]
      rfl
    rw [hp]
    have := hl2 i j (x + δ) x
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hL2le i j) (norm_nonneg _))
lemma jint_add (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Differentiable ℝ f) (x0 δ y : EuclideanSpace ℝ (Fin d)) :
    jint f (x0 + δ) y = jint (shiftD f δ) x0 y + jint f x0 y := by
  unfold jint
  rw [fderiv_shiftD hf]
  simp only [shiftD, ContinuousLinearMap.sub_apply]
  rw [add_right_comm x0 y δ]
  ring
end shift
section cont
variable {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
lemma measurable_wt : Measurable (wt : EuclideanSpace ℝ (Fin d) → ℝ) := by
  unfold wt; exact Continuous.measurable (Continuous.div (by fun_prop) (by fun_prop) (fun p => by positivity))
lemma continuous_jint {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (jint f x) := by
  unfold jint
  have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  refine ((hf.continuous.comp (by fun_prop)).sub continuous_const).sub ?_
  exact Continuous.div ((continuous_const).clm_apply continuous_id) (by fun_prop) (fun p => by positivity)
lemma continuous_jump
    (hfin : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hset : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ∫ y, jint f z.2 y ∂(ν z)) := by
  have hw : ∀ z, Integrable (wt : EuclideanSpace ℝ (Fin d) → ℝ) (ν z) := hfin
  obtain ⟨-, Mν, hMν⟩ := hset Set.univ MeasurableSet.univ
  have hMν' : ∀ z, ∫ y, wt y ∂(ν z) ≤ Mν := fun z => by
    have := (le_abs_self _).trans (hMν z)
    rwa [Measure.restrict_univ] at this
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  obtain ⟨A0, A1, A2, hA⟩ := C2Bnd_of_cs hf hfc
  set Cf := 4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2) with hCf
  obtain ⟨C, hC0, hCs⟩ := shiftD_C2Bnd hf hfc
  set C' := 4 * C + 3 * C + 2 * ((d : ℝ) ^ 2 * C) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have hshift : ∀ δ x y, |jint (shiftD f δ) x y| ≤ C' * ‖δ‖ * wt y := by
    intro δ x y
    have := (hCs δ).jump_bound x y
    refine this.trans (le_of_eq ?_)
    rw [hC']; ring
  have hint : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ) z, Measurable g → (∀ y, |g y| ≤ K * wt y) →
      Integrable g (ν z) := fun g K z hg hgb =>
    Integrable.mono' ((hw z).const_mul K) hg.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hgb y)
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => jint f z0.2 y / wt y with hφ
  have hφm : Measurable φ := (continuous_jint hf z0.2).measurable.div measurable_wt
  have hφb : ∀ y, |φ y| ≤ Cf := by
    intro y
    rcases eq_or_ne (wt y) 0 with h | h
    · have := hA.A0_nonneg; have := hA.A1_nonneg; have := hA.A2'_nonneg
      simp only [hφ, h, div_zero, abs_zero]; rw [hCf]; linarith
    · rw [hφ, abs_div, abs_of_nonneg (wt_nonneg y), div_le_iff₀ (lt_of_le_of_ne (wt_nonneg y) (Ne.symm h))]
      exact hA.jump_bound z0.2 y
  have hφeq : ∀ z, ∫ y, jint f z0.2 y ∂(ν z) = ∫ y, φ y * wt y ∂(ν z) := by
    intro z
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    rcases eq_or_ne (wt y) 0 with h | h
    · have := hA.jump_bound z0.2 y
      rw [h, mul_zero] at this
      simp only [hφ, h, mul_zero]
      exact abs_nonpos_iff.mp this
    · simp only [hφ]; field_simp
  have hB : ContinuousAt (fun z => ∫ y, φ y * wt y ∂(ν z)) z0 :=
    (continuous_wint hfin (fun Γ hΓ => (hset Γ hΓ).1) Mν hMν' hφm hφb).continuousAt
  have hkey : ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d),
      |∫ y, jint f z.2 y ∂(ν z) - ∫ y, jint f z0.2 y ∂(ν z0)| ≤
        C' * ‖z.2 - z0.2‖ * Mν + |∫ y, φ y * wt y ∂(ν z) - ∫ y, φ y * wt y ∂(ν z0)| := by
    intro z
    have hsplit : ∀ y, jint f z.2 y = jint (shiftD f (z.2 - z0.2)) z0.2 y + jint f z0.2 y := by
      intro y
      have := jint_add f hdf z0.2 (z.2 - z0.2) y
      rwa [add_sub_cancel] at this
    have hm1 : Measurable (jint (shiftD f (z.2 - z0.2)) z0.2) := by
      unfold jint
      have hsD : ContDiff ℝ ∞ (shiftD f (z.2 - z0.2)) :=
        (hf.comp (contDiff_id.add contDiff_const)).sub hf
      exact (continuous_jint hsD z0.2).measurable
    have hi1 := hint _ (C' * ‖z.2 - z0.2‖) z hm1 (hshift _ _)
    have hi2 := hint _ Cf z (continuous_jint hf z0.2).measurable (fun y => hA.jump_bound z0.2 y)
    rw [show (fun y => jint f z.2 y) = fun y => jint (shiftD f (z.2 - z0.2)) z0.2 y + jint f z0.2 y from
      funext hsplit, integral_add hi1 hi2, hφeq, hφeq]
    have h1 : |∫ y, jint (shiftD f (z.2 - z0.2)) z0.2 y ∂(ν z)| ≤ C' * ‖z.2 - z0.2‖ * Mν := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le ((hw z).const_mul (C' * ‖z.2 - z0.2‖))
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hshift _ _ _)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hMν' z) (by positivity)
    calc _ = |∫ y, jint (shiftD f (z.2 - z0.2)) z0.2 y ∂(ν z) +
          (∫ y, φ y * wt y ∂(ν z) - ∫ y, φ y * wt y ∂(ν z0))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 le_rfl)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => C' * ‖z.2 - z0.2‖ * Mν +
    |∫ y, φ y * wt y ∂(ν z) - ∫ y, φ y * wt y ∂(ν z0)|) (fun z => norm_nonneg _)
    (fun z => by rw [Real.norm_eq_abs]; exact hkey z) ?_
  have ht1 : Tendsto (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => C' * ‖z.2 - z0.2‖ * Mν) (𝓝 z0)
      (𝓝 (C' * ‖z0.2 - z0.2‖ * Mν)) :=
    ((continuous_const.mul ((continuous_snd.sub continuous_const).norm)).mul continuous_const).continuousAt
  rw [sub_self, norm_zero, mul_zero, zero_mul] at ht1
  have ht2 := (hB.sub_const (∫ y, φ y * wt y ∂(ν z0))).abs
  rw [sub_self, abs_zero] at ht2
  simpa using ht1.add ht2
lemma continuous_Lop
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    (hfin : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hset : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Continuous (Lop a b ν f) := by
  have hD1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have e : Lop a b ν f = fun z => (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (a z (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) z.2 (EuclideanSpace.single i 1)) +
      fderiv ℝ f z.2 (b z) + ∫ y, jint f z.2 y ∂(ν z) := by
    funext z; rfl
  rw [e]
  refine ((continuous_const.mul ?_).add ?_).add (continuous_jump hfin hset hf hfc)
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    have hq : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (EuclideanSpace.single j (1:ℝ))) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (hc.comp ha).mul (((hq.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_snd)
  · exact (hD1.comp continuous_snd).clm_apply hb
lemma Lop_sub_drift
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    Lop a b ν f z - Lop a b' ν f z = fderiv ℝ f z.2 (b z - b' z) := by
  show (EthierKurtz.levyTypeOperator a b ν f z.1 z.2) - EthierKurtz.levyTypeOperator a b' ν f z.1 z.2 = _
  unfold EthierKurtz.levyTypeOperator EthierKurtz.diffusionOperator
  rw [map_sub]
  ring
end cont
end LevyEA
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace LevyEA
variable {d : ℕ}
lemma kry_bridge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (p : ℝ) (hp : 1 < p) (T R N ε : ℝ) (hN : 0 ≤ N) (hε : 0 ≤ ε)
    (hK : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
      ∫⁻ w, (∫⁻ u in Set.Icc (0 : ℝ) T,
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun x => ENNReal.ofReal (g (u, x))) (X u.toNNReal w)) ∂P ≤
        ENNReal.ofReal N *
          (∫⁻ z in Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ENNReal.ofReal (g z) ^ p) ^ (1 / p) + ENNReal.ofReal ε)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ) (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgB : ∀ z, g z ≤ B) (hgV : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
      z.2 ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R → g z = 0)
    (hfin : eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞) :
    ∫ w, (∫ u in s..t, g (u, X u.toNNReal w)) ∂P ≤
      N * (eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal + ε * B := by
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc s t ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hB0 : 0 ≤ B := (hg0 (0, 0)).trans (hgB (0, 0))
  have hp0 : 0 < p := by linarith
  have hXu : ∀ w, Measurable (fun u : ℝ => X u.toNNReal w) := fun w =>
    hX.comp (measurable_id.real_toNNReal.prodMk measurable_const)
  have hgu : ∀ w, Measurable (fun u : ℝ => g (u, X u.toNNReal w)) := fun w =>
    hgm.comp (measurable_id.prodMk (hXu w))
  have hIw : ∀ w, ∫ u in s..t, g (u, X u.toNNReal w) = ∫ u in Ioc s t, g (u, X u.toNNReal w) :=
    fun w => intervalIntegral.integral_of_le hst
  have hint_u : ∀ w, IntegrableOn (fun u => g (u, X u.toNNReal w)) (Ioc s t) volume := fun w =>
    Measure.integrableOn_of_bounded (M := B) (by simp) (hgu w).aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hgB _)
  have hImeas : Measurable (fun w => ∫ u in Ioc s t, g (u, X u.toNNReal w)) := by
    have : StronglyMeasurable (Function.uncurry fun (w : Ω) (u : ℝ) => g (u, X u.toNNReal w)) :=
      (hgm.comp (measurable_snd.prodMk (hX.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)))).stronglyMeasurable
    exact (this.integral_prod_right (ν := volume.restrict (Ioc s t))).measurable
  have hI0 : ∀ w, 0 ≤ ∫ u in Ioc s t, g (u, X u.toNNReal w) := fun w =>
    setIntegral_nonneg measurableSet_Ioc fun u _ => hg0 _
  have hIB : ∀ w, ∫ u in Ioc s t, g (u, X u.toNNReal w) ≤ B * (t - s) := by
    intro w
    calc ∫ u in Ioc s t, g (u, X u.toNNReal w) ≤ ∫ u in Ioc s t, B :=
          setIntegral_mono_on (hint_u w) (integrableOn_const (by simp)) measurableSet_Ioc
            fun u _ => hgB _
      _ = B * (t - s) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hst, smul_eq_mul, mul_comm]
  have hIint : Integrable (fun w => ∫ u in Ioc s t, g (u, X u.toNNReal w)) P :=
    Integrable.of_bound hImeas.aestronglyMeasurable (B * (t - s)) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hI0 w)]; exact hIB w)
  simp_rw [hIw]
  rcases hB0.lt_or_eq with hBpos | hBz
  swap
  ·
    have hz : ∀ z, g z = 0 := fun z => le_antisymm ((hgB z).trans hBz.symm.le) (hg0 z)
    simp only [hz, integral_zero]
    positivity
  set g' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => S.indicator g z / B with hg'
  have hg'm : Measurable g' := (hgm.indicator hSm).div_const _
  have hg'01 : ∀ z, 0 ≤ g' z ∧ g' z ≤ 1 := by
    intro z
    have h0 : 0 ≤ S.indicator g z := Set.indicator_nonneg (fun z _ => hg0 z) z
    have h1 : S.indicator g z ≤ B := by
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]; exact hgB z
      · rw [Set.indicator_of_notMem hz]; exact hB0
    exact ⟨div_nonneg h0 hB0, (div_le_one hBpos).2 h1⟩
  have hK' := hK g' hg'm hg'01
  set cB := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R with hcB
  set H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun q => cB.indicator (fun x => ENNReal.ofReal (g' (q.1, x))) q.2
    with hH
  have hBne : ENNReal.ofReal B ≠ ⊤ := ENNReal.ofReal_ne_top
  have hBne0 : ENNReal.ofReal B ≠ 0 := by simpa using hBpos
  have hpt : ∀ u ∈ Ioc s t, ∀ x, ENNReal.ofReal (g (u, x)) = ENNReal.ofReal B * H (u, x) := by
    intro u hu x
    have huS : (u, x) ∈ S := ⟨⟨hu.1.le, hu.2⟩, mem_univ _⟩
    by_cases hx : x ∈ cB
    · simp only [hH, Set.indicator_of_mem hx, hg', Set.indicator_of_mem huS]
      rw [← ENNReal.ofReal_mul hB0, mul_div_cancel₀ _ hBpos.ne']
    · simp only [hH, Set.indicator_of_notMem hx, mul_zero, hgV (u, x) hx, ENNReal.ofReal_zero]
  have hL : ∀ w, ENNReal.ofReal (∫ u in Ioc s t, g (u, X u.toNNReal w)) ≤
      ENNReal.ofReal B * ∫⁻ u in Set.Icc (0 : ℝ) T, cB.indicator
        (fun x => ENNReal.ofReal (g' (u, x))) (X u.toNNReal w) := by
    intro w
    rw [ofReal_integral_eq_lintegral_ofReal (hint_u w) (ae_of_all _ fun u => hg0 _),
      ← lintegral_const_mul' _ _ hBne]
    calc ∫⁻ u in Ioc s t, ENNReal.ofReal (g (u, X u.toNNReal w))
        = ∫⁻ u in Ioc s t, ENNReal.ofReal B * H (u, X u.toNNReal w) :=
          setLIntegral_congr_fun measurableSet_Ioc fun u hu => hpt u hu _
      _ ≤ ∫⁻ u in Set.Icc (0 : ℝ) T, ENNReal.ofReal B * H (u, X u.toNNReal w) :=
          lintegral_mono_set fun u hu => ⟨hs.trans hu.1.le, hu.2.trans htT⟩
  set Y := ∫⁻ z, ENNReal.ofReal (S.indicator g z) ^ p with hY
  have hE : eLpNorm (S.indicator g) (ENNReal.ofReal p) volume = Y ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by simp [hp0]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, hY]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [Real.enorm_eq_ofReal (Set.indicator_nonneg (fun z _ => hg0 z) z)]
  have hΦ : (∫⁻ z in Set.Icc (0 : ℝ) T ×ˢ cB, ENNReal.ofReal (g' z) ^ p) ^ (1 / p) ≤
      Y ^ (1 / p) * (ENNReal.ofReal B)⁻¹ := by
    have h1 : ∫⁻ z in Set.Icc (0 : ℝ) T ×ˢ cB, ENNReal.ofReal (g' z) ^ p ≤
        (ENNReal.ofReal B ^ p)⁻¹ * Y := by
      refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
      rw [hY, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by
        exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hBne0) hBne).ne'))]
      refine lintegral_congr fun z => ?_
      rw [hg', ENNReal.ofReal_div_of_pos hBpos, ENNReal.div_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv,
        mul_comm]
    calc (∫⁻ z in Set.Icc (0 : ℝ) T ×ˢ cB, ENNReal.ofReal (g' z) ^ p) ^ (1 / p)
        ≤ ((ENNReal.ofReal B ^ p)⁻¹ * Y) ^ (1 / p) := ENNReal.rpow_le_rpow h1 (by positivity)
      _ = Y ^ (1 / p) * (ENNReal.ofReal B)⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow, ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
          exact mul_comm _ _
  have hYf : Y ^ (1 / p) ≠ ⊤ := by rw [← hE]; exact hfin
  have hmain : ENNReal.ofReal (∫ w, (∫ u in Ioc s t, g (u, X u.toNNReal w)) ∂P) ≤
      ENNReal.ofReal (N * (eLpNorm (S.indicator g) (ENNReal.ofReal p) volume).toReal + ε * B) := by
    rw [ofReal_integral_eq_lintegral_ofReal hIint (ae_of_all _ hI0)]
    calc ∫⁻ w, ENNReal.ofReal (∫ u in Ioc s t, g (u, X u.toNNReal w)) ∂P
        ≤ ∫⁻ w, ENNReal.ofReal B * (∫⁻ u in Set.Icc (0 : ℝ) T, cB.indicator
            (fun x => ENNReal.ofReal (g' (u, x))) (X u.toNNReal w)) ∂P := lintegral_mono hL
      _ = ENNReal.ofReal B * ∫⁻ w, (∫⁻ u in Set.Icc (0 : ℝ) T, cB.indicator
            (fun x => ENNReal.ofReal (g' (u, x))) (X u.toNNReal w)) ∂P := lintegral_const_mul' _ _ hBne
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal N * (Y ^ (1 / p) * (ENNReal.ofReal B)⁻¹) + ENNReal.ofReal ε) := by
          gcongr
          exact hK'.trans (by gcongr)
      _ = ENNReal.ofReal N * Y ^ (1 / p) + ENNReal.ofReal (ε * B) := by
          rw [mul_add, ← mul_assoc, mul_comm (ENNReal.ofReal B) (ENNReal.ofReal N), mul_assoc,
            ← mul_assoc (ENNReal.ofReal B), mul_comm (ENNReal.ofReal B) (Y ^ (1 / p)), mul_assoc,
            ENNReal.mul_inv_cancel hBne0 hBne, mul_one, ← ENNReal.ofReal_mul hB0, mul_comm B ε]
      _ = ENNReal.ofReal (N * (eLpNorm (S.indicator g) (ENNReal.ofReal p) volume).toReal + ε * B) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hN, hE,
            ENNReal.ofReal_toReal hYf]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmain
end LevyEA
end
section
open MeasureTheory Filter Topology Metric
open scoped NNReal ENNReal Convolution ContDiff
namespace LevyEA
variable {d : ℕ}
noncomputable def mrad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
lemma mrad_pos (n : ℕ) : 0 < mrad n := by unfold mrad; positivity
lemma tendsto_mrad : Tendsto mrad atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall mrad_pos⟩
  exact tendsto_one_div_add_atTop_nhds_zero_nat
noncomputable def mbump {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (n : ℕ) :
    ContDiffBump (0 : G) :=
  ⟨mrad n / 2, mrad n, by have := mrad_pos n; positivity, by have := mrad_pos n; linarith⟩
instance instIsAddHaarVolProd : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
  show (volume.prod volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure
  infer_instance
noncomputable def kern (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (mbump n : ContDiffBump (0 : ℝ)).normed volume z.1 *
    (mbump n : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed volume z.2
lemma kern_nonneg (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : 0 ≤ kern n z :=
  mul_nonneg (ContDiffBump.nonneg_normed _ _) (ContDiffBump.nonneg_normed _ _)
lemma kern_contDiff (n : ℕ) : ContDiff ℝ ∞ (kern (d := d) n) := by
  unfold kern
  exact (((mbump n : ContDiffBump (0 : ℝ)).contDiff_normed (μ := volume) (n := ⊤)).comp contDiff_fst).mul
    (((mbump n : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).contDiff_normed (μ := volume) (n := ⊤)).comp
      contDiff_snd)
lemma kern_eq_zero (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) (hz : mrad n ≤ ‖z‖) :
    kern n z = 0 := by
  unfold kern
  rw [Prod.norm_def] at hz
  rcases le_max_iff.mp hz with h | h
  · have : z.1 ∉ Function.support ((mbump n : ContDiffBump (0 : ℝ)).normed volume) := by
      rw [ContDiffBump.support_normed_eq]
      simp only [mem_ball, dist_zero_right, not_lt]
      exact h
    rw [Function.notMem_support.mp this, zero_mul]
  · have : z.2 ∉ Function.support
        ((mbump n : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed volume) := by
      rw [ContDiffBump.support_normed_eq]
      simp only [mem_ball, dist_zero_right, not_lt]
      exact h
    rw [Function.notMem_support.mp this, mul_zero]
lemma kern_hasCompactSupport (n : ℕ) : HasCompactSupport (kern (d := d) n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × EuclideanSpace ℝ (Fin d)) (mrad n))
    fun z hz => kern_eq_zero n z ?_
  simp only [mem_closedBall, dist_zero_right, not_le] at hz
  exact hz.le
lemma integral_kern (n : ℕ) : ∫ z, kern (d := d) n z = 1 := by
  unfold kern
  rw [show (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) = volume.prod volume from rfl,
    integral_prod_mul, ContDiffBump.integral_normed, ContDiffBump.integral_normed, one_mul]
lemma integral_kern_sub (n : ℕ) (z0 : ℝ × EuclideanSpace ℝ (Fin d)) :
    ∫ y, kern n (z0 - y) = 1 := by
  rw [integral_sub_left_eq_self (fun y => kern n y), integral_kern]
lemma measureReal_closedBall_prod (z0 : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).real (closedBall z0 r) =
      (volume : Measure ℝ).real (closedBall z0.1 r) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (closedBall z0.2 r) := by
  rw [← closedBall_prod_same]
  simp only [Measure.real]
  rw [show (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) = volume.prod volume from rfl,
    Measure.prod_prod, ENNReal.toReal_mul]
lemma kern_le (n : ℕ) (z0 y : ℝ × EuclideanSpace ℝ (Fin d)) :
    kern n (z0 - y) ≤ (2 : ℝ) ^ (1 + d) /
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).real (closedBall z0 (mrad n)) := by
  have hR := (mbump n : ContDiffBump (0 : ℝ)).normed_le_div_measure_closedBall_rOut
    (μ := volume) 2 (by show mrad n ≤ 2 * (mrad n / 2); linarith) (z0 - y).1
  have hE := (mbump n : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed_le_div_measure_closedBall_rOut
    (μ := volume) 2 (by show mrad n ≤ 2 * (mrad n / 2); linarith) (z0 - y).2
  simp only [Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin] at hR hE
  rw [measureReal_closedBall_prod]
  have e1 : (volume : Measure ℝ).real (closedBall z0.1 (mrad n)) =
      (volume : Measure ℝ).real (closedBall (0 : ℝ) (mrad n)) := by
    exact Measure.addHaar_real_closedBall_center _ _ _
  have e2 : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (closedBall z0.2 (mrad n)) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (mrad n)) :=
    Measure.addHaar_real_closedBall_center _ _ _
  rw [e1, e2, pow_add, ← div_mul_div_comm]
  unfold kern
  exact mul_le_mul hR hE (ContDiffBump.nonneg_normed _ _) (le_trans (ContDiffBump.nonneg_normed _ _) hR)
noncomputable def moll {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → F) : ℝ × EuclideanSpace ℝ (Fin d) → F :=
  kern n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
section moll
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
lemma moll_apply (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → F) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    moll n g z = ∫ y, kern n y • g (z - y) := by
  simp only [moll, convolution_def, ContinuousLinearMap.lsmul_apply]
lemma ae_tendsto_moll (g : ℝ × EuclideanSpace ℝ (Fin d) → F) (hg : LocallyIntegrable g volume) :
    ∀ᵐ z0, Tendsto (fun n => moll n g z0) atTop (𝓝 (g z0)) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))).ae_tendsto_average_norm_sub hg] with z0 h0
  simp only [moll, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  have := (h0.comp (Besicovitch.tendsto_filterAt volume z0)).comp tendsto_mrad
  apply tendsto_integral_smul_of_tendsto_average_norm_sub ((2 : ℝ) ^ (1 + d)) this
  · exact Eventually.of_forall fun n => hg.integrableOn_isCompact (isCompact_closedBall _ _)
  · exact tendsto_const_nhds.congr fun n => (integral_kern_sub n z0).symm
  · filter_upwards with n
    intro y hy
    by_contra h
    apply hy
    apply kern_eq_zero
    simp only [Function.comp, mem_closedBall, dist_eq_norm, not_le] at h
    rw [norm_sub_rev]; exact h.le
  · filter_upwards with n y
    rw [abs_of_nonneg (kern_nonneg _ _)]; exact kern_le n z0 y
lemma integrable_kern (n : ℕ) : Integrable (kern (d := d) n) :=
  (kern_contDiff n).continuous.integrable_of_hasCompactSupport (kern_hasCompactSupport n)
lemma integrable_kern_smul (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => kern n y • g (z - y)) := by
  have hm : AEStronglyMeasurable (fun y => g (z - y)) volume :=
    hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume z)
  exact (integrable_kern n).smul_bdd B hm (ae_of_all _ fun y => hB _)
lemma norm_moll_le (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖moll n g z‖ ≤ B := by
  rw [moll_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ y, ‖kern n y • g (z - y)‖ ≤ ∫ y, kern n y * B := by
        refine integral_mono (integrable_kern_smul n g hg B hB z).norm
          ((integrable_kern n).mul_const B) fun y => ?_
        rw [norm_smul, Real.norm_of_nonneg (kern_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hB _) (kern_nonneg _ _)
    _ = B := by rw [integral_mul_const, integral_kern, one_mul]
lemma clm_moll {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    (Λ : F →L[ℝ] F') (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Λ (moll n g z) = moll n (fun y => Λ (g y)) z := by
  rw [moll_apply, moll_apply, ← ContinuousLinearMap.integral_comp_comm Λ
    (integrable_kern_smul n g hg B hB z)]
  simp only [map_smul]
lemma moll_sub (n : ℕ) (g g' : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B)
    (hg' : AEStronglyMeasurable g' volume) (B' : ℝ) (hB' : ∀ z, ‖g' z‖ ≤ B') (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    moll n (fun y => g y - g' y) z = moll n g z - moll n g' z := by
  rw [moll_apply, moll_apply, moll_apply, ← integral_sub (integrable_kern_smul n g hg B hB z)
    (integrable_kern_smul n g' hg' B' hB' z)]
  simp only [smul_sub]
lemma le_moll (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B) (c : ℝ) (hc : ∀ z, c ≤ g z)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : c ≤ moll n g z := by
  rw [moll_apply]
  calc c = ∫ y, kern (d := d) n y * c := by rw [integral_mul_const, integral_kern, one_mul]
    _ ≤ ∫ y, kern n y • g (z - y) := by
        refine integral_mono ((integrable_kern n).mul_const c) (integrable_kern_smul n g hg B hB z)
          fun y => ?_
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hc _) (kern_nonneg _ _)
lemma contDiff_moll (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : LocallyIntegrable g volume) : ContDiff ℝ ∞ (moll n g) :=
  (kern_hasCompactSupport n).contDiff_convolution_left _ (kern_contDiff n) hg
lemma locallyIntegrable_of_bdd (g : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B) :
    LocallyIntegrable g volume := by
  refine (locallyIntegrable_iff).2 fun K hK => ?_
  exact Measure.integrableOn_of_bounded (M := B) hK.measure_lt_top.ne hg
    (ae_of_all _ hB)
end moll
end LevyEA
namespace LevyEA
variable {d : ℕ}
def extT {F : Type*} (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F) : ℝ × EuclideanSpace ℝ (Fin d) → F :=
  fun z => a (z.1.toNNReal, z.2)
noncomputable def mollC {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F) : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F :=
  fun z => moll n (extT a) ((z.1 : ℝ), z.2)
section coeff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
lemma measurable_extT {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a) :
    Measurable (extT a) :=
  ha.comp (measurable_real_toNNReal.prodMap measurable_id)
lemma aesm_extT {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a) :
    AEStronglyMeasurable (extT a) volume :=
  (measurable_extT ha).aestronglyMeasurable
lemma isometry_coe_prod :
    Isometry (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ((z.1 : ℝ), z.2)) :=
  Isometry.prodMap (fun _ _ => rfl) isometry_id
lemma contDiff_moll_extT (n : ℕ) {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a)
    (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B) : ContDiff ℝ ∞ (moll n (extT a)) :=
  contDiff_moll n _ (locallyIntegrable_of_bdd _ (aesm_extT ha) B fun z => hB _)
lemma continuous_mollC (n : ℕ) {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a)
    (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B) : Continuous (mollC n a) :=
  (contDiff_moll_extT n ha B hB).continuous.comp isometry_coe_prod.continuous
lemma locallyLipschitz_mollC (n : ℕ) {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a)
    (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B) : LocallyLipschitz (mollC n a) := by
  have h1 : LocallyLipschitz (moll n (extT a)) :=
    ((contDiff_moll_extT n ha B hB).of_le (by simp)).locallyLipschitz
  exact h1.comp isometry_coe_prod.lipschitz.locallyLipschitz
lemma norm_mollC_le (n : ℕ) {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a)
    (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B) (z) : ‖mollC n a z‖ ≤ B :=
  norm_moll_le n _ (aesm_extT ha) B (fun _ => hB _) _
lemma ae_tendsto_mollC {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a)
    (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B) :
    ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d), 0 ≤ z.1 →
      Tendsto (fun n => mollC n a (z.1.toNNReal, z.2)) atTop (𝓝 (a (z.1.toNNReal, z.2))) := by
  filter_upwards [ae_tendsto_moll (extT a) (locallyIntegrable_of_bdd _ (aesm_extT ha) B fun z => hB _)]
    with z hz hz0
  have e : ∀ n, mollC n a (z.1.toNNReal, z.2) = moll n (extT a) z := fun n => by
    simp only [mollC, Real.coe_toNNReal _ hz0]
  simp only [e]
  exact hz
end coeff
end LevyEA
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff
namespace LevyEA
open LevyRC EthierKurtz
variable {d : ℕ}
lemma map_eq_of_fdd {Ωs : ℕ → Type} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d)) (hX0 : ∀ n, Measurable (X n 0))
    {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY0 : Measurable (Y 0))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (h0 : ∀ n, Measure.map (X n 0) (P n) = μ) (φ : ℕ → ℕ)
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X (φ n) (t i) w) ∂P (φ n)) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q))) :
    Measure.map (Y 0) Q = μ := by
  haveI : IsProbabilityMeasure (Measure.map (Y 0) Q) := Measure.isProbabilityMeasure_map hY0.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  let F : (Fin 1 → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
    g.compContinuous ⟨fun x => x 0, continuous_apply 0⟩
  have h1 := hfdd 1 (fun _ => 0) F
  have e1 : ∀ n, ∫ w, F (fun i => X (φ n) ((fun _ => (0 : ℝ≥0)) i) w) ∂P (φ n) = ∫ x, g x ∂μ := by
    intro n
    rw [← h0 (φ n), integral_map (hX0 (φ n)).aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  have e2 : ∫ w, F (fun i => Y ((fun _ => (0 : ℝ≥0)) i) w) ∂Q = ∫ x, g x ∂(Measure.map (Y 0) Q) := by
    rw [integral_map hY0.aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  simp_rw [e1] at h1
  rw [e2] at h1
  exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
theorem existence_main (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          SolvesLevyTypeMartingaleProblem a b ν μ P X := by
  obtain ⟨M, hM⟩ := hbounded
  have haB : ∀ z, ‖a z‖ ≤ M := fun z => (hM z).1
  have hbB : ∀ z, ‖b z‖ ≤ M := fun z => (hM z).2
  obtain ⟨p, hp, hKry⟩ :=
    EthierKurtz.levy_type_occupation_bound d a ν M ha haB hsym hpos hfinite hsetwise μ
  set bn : ℕ → ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun n => mollC n b with hbn
  have hbnc : ∀ n, Continuous (bn n) := fun n => continuous_mollC n hb M hbB
  have hbnB : ∀ n z, ‖bn n z‖ ≤ M := fun n z => norm_mollC_le n hb M hbB z
  choose Ωs ms Ps hPs Xs hXs using fun n =>
    EthierKurtz.levy_type_martingale_existence_continuous_drift d a (bn n) ν ha (hbnc n)
      ⟨M, fun z => ⟨haB z, hbnB n z⟩⟩ hsym hpos hfinite hsetwise μ
  letI : ∀ n, MeasurableSpace (Ωs n) := ms
  haveI : ∀ n, IsProbabilityMeasure (Ps n) := hPs
  have hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => Xs n z.1 z.2) := fun n => (hXs n).1
  obtain ⟨htight, hcont⟩ := EthierKurtz.levy_type_solutions_tight_of_measurable d a ν M haB ha.measurable hfinite hsetwise μ
  obtain ⟨φ, hφ, Ω', m', Q, hQ, Y, hYm, hfdd⟩ := EthierKurtz.process_fdd_compactness Ωs Ps Xs hXm
    (fun T ε hε => by
      obtain ⟨R, hR⟩ := htight T ε hε
      exact ⟨R, fun n t ht => hR (bn n) (hbnc n).measurable (hbnB n) (Ωs n) (ms n) (Ps n) (hPs n)
        (Xs n) (hXs n) t ht⟩)
    (fun T ε hε => by
      obtain ⟨δ, hδ, hR⟩ := hcont T ε hε
      exact ⟨δ, hδ, fun n s t hs ht hst => hR (bn n) (hbnc n).measurable (hbnB n) (Ωs n) (ms n) (Ps n)
        (hPs n) (Xs n) (hXs n) s t hs ht hst⟩)
  letI : MeasurableSpace Ω' := m'
  refine ⟨Ω', m', Q, hQ, Y, hYm, ?_, ?_⟩
  · exact map_eq_of_fdd Ps Xs (fun n => (hXm n).comp (measurable_const.prodMk measurable_id)) Q Y
      (hYm.comp (measurable_const.prodMk measurable_id)) μ (fun n => (hXs n).2.1) φ hfdd
  intro f hf hfc s t hst k r hr hh
  obtain ⟨R0, hR0⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set R : ℝ := max R0 0 with hR
  have hR0' : tsupport f ⊆ Metric.closedBall 0 R := hR0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  set V : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (R + 1) with hV
  have hDf0 : ∀ x, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R → fderiv ℝ f x = 0 :=
    fun x hx => fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (hR0' h))
  have hDfV : ∀ x, x ∉ V → fderiv ℝ f x = 0 := fun x hx => hDf0 x (fun h => hx (by
    rw [hV, Metric.mem_ball]; rw [Metric.mem_closedBall] at h; linarith))
  obtain ⟨A0, A1, A2, hA⟩ := C2Bnd_of_cs hf hfc
  obtain ⟨-, Mν, hMν⟩ := hsetwise Set.univ MeasurableSet.univ
  set CG : ℝ := (1 / 2) * (∑ _i : Fin d, ∑ _j : Fin d, M * A2) + A1 * M +
    (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * Mν with hCG
  have hbnd : ∀ b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), (∀ z, ‖b' z‖ ≤ M) →
      ∀ z, |Lop a b' ν f z| ≤ CG := fun b' hb' =>
    Lop_bound_C2 (a := a) (b := b') (ν := ν) (fun z => ⟨haB z, hb' z⟩) hfinite hMν hA
  have hCG0 : 0 ≤ CG := (abs_nonneg _).trans (hbnd b hbB (0, 0))
  obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hfb : ∀ x, |f x| ≤ Cf := fun x => by rw [← Real.norm_eq_abs]; exact hCf x
  set G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun u x => Lop a b ν f (u.toNNReal, x) with hG
  set Gn : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun j u x => Lop a (bn (φ j)) ν f (u.toNNReal, x)
    with hGn
  have hmeasT : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1.toNNReal, q.2)) :=
    measurable_fst.real_toNNReal.prodMk measurable_snd
  have hGm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) => G q.1 q.2) :=
    (measurable_Lop ha.measurable hb ⟨M, hM⟩ hfinite hsetwise hf).comp hmeasT
  have hLc : ∀ j, Continuous (Lop a (bn (φ j)) ν f) := fun j =>
    continuous_Lop ha (hbnc _) hfinite hsetwise hf hfc
  have hGnm : ∀ j, Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) => Gn j q.1 q.2) := fun j =>
    (hLc j).measurable.comp hmeasT
  have hGnc : ∀ j u, Continuous (Gn j u) := fun j u =>
    (hLc j).comp (continuous_const.prodMk continuous_id)
  have hdiff : ∀ j u x, Gn j u x - G u x = fderiv ℝ f x (bn (φ j) (u.toNNReal, x) - b (u.toNNReal, x)) :=
    fun j u x => Lop_sub_drift a _ _ f (u.toNNReal, x)
  have hsupp : ∀ j u x, x ∉ V → Gn j u x = G u x := fun j u x hx => by
    have := hdiff j u x
    rw [hDfV x hx, ContinuousLinearMap.zero_apply] at this
    linarith
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))), 0 ≤ z.1 →
      Tendsto (fun j => Gn j z.1 z.2) atTop (𝓝 (G z.1 z.2)) := by
    filter_upwards [ae_tendsto_mollC hb M hbB] with z hz hz0
    have h1 : Tendsto (fun j => bn (φ j) (z.1.toNNReal, z.2) - b (z.1.toNNReal, z.2)) atTop
        (𝓝 (b (z.1.toNNReal, z.2) - b (z.1.toNNReal, z.2))) :=
      ((hz hz0).comp hφ.tendsto_atTop).sub_const _
    rw [sub_self] at h1
    have h2 := ((fderiv ℝ f z.2).continuous.tendsto 0).comp h1
    rw [map_zero] at h2
    have h3 : Tendsto (fun j => G z.1 z.2 + (Gn j z.1 z.2 - G z.1 z.2)) atTop (𝓝 (G z.1 z.2 + 0)) := by
      refine tendsto_const_nhds.add ?_
      simp_rw [hdiff]
      exact h2
    simpa using h3
  obtain ⟨hfin, hLp⟩ := lp_tendsto (fun _ _ => (0 : ℝ)) measurable_const
    (fun j u x => Gn j u x - G u x) (fun j => (hGnm j).sub hGm) (CG + CG)
    (fun u x => by simp; positivity)
    (fun j u x => (abs_sub _ _).trans (add_le_add (hbnd _ (hbnB _) _) (hbnd b hbB _)))
    (Metric.closedBall 0 R) (isCompact_closedBall _ _) (fun u x _ => rfl)
    (fun j u x hx => by rw [hdiff, hDf0 x hx, ContinuousLinearMap.zero_apply])
    s t s.2 p (by linarith)
    (by
      filter_upwards [hae] with z hz hz0
      have := (hz hz0).sub_const (G z.1 z.2)
      simpa using this)
  simp only [sub_zero] at hfin hLp
  have hKX : ∀ ε : ℝ, 0 < ε → ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ j (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ),
      Measurable g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ B) → (∀ z, z.2 ∉ V → g z = 0) →
      eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ⊤ →
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), g (u, Xs (φ j) u.toNNReal w)) ∂Ps (φ j) ≤
        C1 * (eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal + ε * B := by
    intro ε hε
    obtain ⟨N, hN0, hN⟩ := hKry t (R + 1) ε hε
    refine ⟨N, hN0, fun j g B hgm hg0 hgB hgV hgf => ?_⟩
    exact kry_bridge (Ps (φ j)) (Xs (φ j)) (hXm _) p hp t (R + 1) N ε hN0 hε.le
      (fun g' hg'm hg'01 => hN (bn (φ j)) (hbnc _).measurable (hbnB _) (Ωs (φ j)) (ms _) (Ps _) (hPs _)
        (Xs _) (hXs _) g' hg'm hg'01)
      s t s.2 hst le_rfl g B hgm hg0 hgB
      (fun z hz => hgV z (fun hzV => hz (Metric.ball_subset_closedBall hzV))) hgf
  have := mp_limit_loc (fun j => Ps (φ j)) (fun j => Xs (φ j)) (fun j => hXm (φ j)) Q Y hYm hfdd f
    hf.continuous Cf hfb G hGm Gn hGnm hGnc CG (fun u x => hbnd b hbB _)
    (fun j u x => hbnd _ (hbnB _) _) V Metric.isOpen_ball hsupp s t hst k r hh
    (fun j => (hXs (φ j)).2.2 f hf hfc s t hst k r hr hh) p hp.le hKX hfin hLp hae
  exact this
end LevyEA
end

open MeasureTheory Filter EthierKurtz
open scoped NNReal Topology ContDiff

theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          SolvesLevyTypeMartingaleProblem a b ν μ P X :=
  LevyEA.existence_main d a b ν ha hb hbounded hsym hpos hfinite hsetwise μ
