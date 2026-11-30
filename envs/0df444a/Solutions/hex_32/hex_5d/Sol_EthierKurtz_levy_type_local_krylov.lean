-- Prove2me | solution 1 for EthierKurtz.levy_type_local_krylov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:02:05.79928+00:00
-- url     : https://prove2.me/submissions/4e082d92-0489-4223-87c8-017c80c6f2f0

import Mathlib
import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem
import Theorems.hex_5f.hex_3e.Thm_EthierKurtz_levy_type_resolvent_identity
import Theorems.hex_8c.hex_8c.Thm_EthierKurtz_levy_potential_estimates_explicit
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace LevyKS
open EthierKurtz
variable {d : ℕ}
lemma coord_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |(L (EuclideanSpace.single j 1)) i| ≤ ‖L‖ := by
  have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j 1)) i
  have h2 := L.le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h1.trans h2
noncomputable def Lop (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (D1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (D2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ℝ :=
  (1 / 2) * (∑ i : Fin d, ∑ j : Fin d,
    (A (EuclideanSpace.single j 1)) i * D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    + D1 v
lemma fderiv_fderiv_apply {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [fderiv_clm_apply (hDf x) (differentiableAt_const v)]
  simp
lemma diffOp_eq
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionOperator a b f x = Lop (a x) (b x) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) := by
  unfold diffusionOperator Lop
  simp only [fderiv_fderiv_apply hf]
lemma Lop_sub (A A' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v v' : EuclideanSpace ℝ (Fin d)) (D1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (D2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    Lop A v D1 D2 - Lop A' v' D1 D2 = Lop (A - A') (v - v') D1 D2 := by
  unfold Lop
  have h : ∀ i j : Fin d, ((A - A') (EuclideanSpace.single j 1)) i =
      (A (EuclideanSpace.single j 1)) i - (A' (EuclideanSpace.single j 1)) i := fun i j => rfl
  simp only [h, map_sub, sub_mul, Finset.sum_sub_distrib]
  ring
lemma abs_Lop_le (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (D1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (D2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    |Lop A v D1 D2| ≤ ((d : ℝ) ^ 2 / 2) * ‖A‖ * ‖D2‖ + ‖D1‖ * ‖v‖ := by
  unfold Lop
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have hterm : ∀ i j : Fin d, |(A (EuclideanSpace.single j 1)) i *
        D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖A‖ * ‖D2‖ := by
      intro i j
      rw [abs_mul]
      refine mul_le_mul (coord_le A i j) ?_ (abs_nonneg _) (norm_nonneg _)
      rw [← Real.norm_eq_abs]
      refine (D2 (EuclideanSpace.single i 1)).le_opNorm _ |>.trans ?_
      refine (mul_le_mul_of_nonneg_right (D2.le_opNorm _) (norm_nonneg _)).trans ?_
      simp
    have hs : |∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single j 1)) i *
        D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        ∑ _i : Fin d, ∑ _j : Fin d, ‖A‖ * ‖D2‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    calc 1 / 2 * |_| ≤ 1 / 2 * ((d : ℝ) * ((d : ℝ) * (‖A‖ * ‖D2‖))) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = ((d : ℝ) ^ 2 / 2) * ‖A‖ * ‖D2‖ := by ring
  · rw [← Real.norm_eq_abs]; exact D1.le_opNorm v
lemma measurable_Lop {α : Type*} [MeasurableSpace α]
    {A : α → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {v : α → EuclideanSpace ℝ (Fin d)} {D1 : α → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {D2 : α → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hA : Measurable A) (hv : Measurable v) (h1 : Measurable D1) (h2 : Measurable D2) :
    Measurable (fun z => Lop (A z) (v z) (D1 z) (D2 z)) := by
  have hcoord : ∀ i j : Fin d, Measurable (fun z => (A z (EuclideanSpace.single j 1)) i) := by
    intro i j
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    exact hc.measurable.comp hA
  have hD2 : ∀ i j : Fin d, Measurable
      (fun z => D2 z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    intro i j
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
        L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by fun_prop
    exact hc.measurable.comp h2
  have hD1 : Measurable (fun z => D1 z (v z)) := by
    have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) =>
        q.1 q.2) := by fun_prop
    exact hc.measurable.comp (h1.prodMk hv)
  unfold Lop
  refine (measurable_const.mul ?_).add hD1
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hcoord i j).mul (hD2 i j)
lemma norm_fderiv_fderiv_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace LevyKS
open EthierKurtz
variable {d : ℕ}
noncomputable def wt (y : EuclideanSpace ℝ (Fin d)) : ℝ := ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)
lemma wt_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ wt y := by unfold wt; positivity
lemma continuous_wt : Continuous (wt : EuclideanSpace ℝ (Fin d) → ℝ) := by
  unfold wt
  exact (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2))
    (fun y => by positivity)
lemma sq_le_two_wt {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ 1) : ‖y‖ ^ 2 ≤ 2 * wt y := by
  unfold wt
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have h1 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖y‖)]
lemma half_le_wt {y : EuclideanSpace ℝ (Fin d)} (hy : 1 ≤ ‖y‖) : 1 / 2 ≤ wt y := by
  unfold wt
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith
noncomputable def jumpOp (m : Measure (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, (f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2)) ∂m
lemma levyTypeOperator_eq
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    levyTypeOperator a b ν f t x =
      diffusionOperator (fun y => a (t, y)) (fun y => b (t, y)) f x + jumpOp (ν (t, x)) f x := rfl
lemma taylor1 {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) {B2 : ℝ}
    (hB2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B2) (x y : EuclideanSpace ℝ (Fin d)) :
    |f (x + y) - f x - fderiv ℝ f x y| ≤ B2 * ‖y‖ ^ 2 := by
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hlip : ∀ v, ‖fderiv ℝ f v - fderiv ℝ f x‖ ≤ B2 * ‖v - x‖ := fun v =>
    (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd2 z) (fun z _ => hB2 z)
      (Set.mem_univ x) (Set.mem_univ v))
  set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v => f v - fderiv ℝ f x v
  have hφd : ∀ v, HasFDerivAt φ (fderiv ℝ f v - fderiv ℝ f x) v := fun v =>
    (hd1 v).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
  have hseg : ∀ v ∈ segment ℝ x (x + y), ‖fderiv ℝ φ v‖ ≤ B2 * ‖y‖ := by
    intro v hv
    rw [(hφd v).fderiv]
    have hB0 : 0 ≤ B2 := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) (hB2 x)
    refine (hlip v).trans (mul_le_mul_of_nonneg_left ?_ hB0)
    rw [segment_eq_image'] at hv
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hv
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have := (convex_segment x (x + y)).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => (hφd v).differentiableAt) hseg (left_mem_segment ℝ x (x + y))
    (right_mem_segment ℝ x (x + y))
  simp only [φ, add_sub_cancel_left, map_add] at this
  rw [← Real.norm_eq_abs]
  calc ‖f (x + y) - f x - fderiv ℝ f x y‖ = ‖f (x + y) - (fderiv ℝ f x x + fderiv ℝ f x y) -
        (f x - fderiv ℝ f x x)‖ := by ring_nf
    _ ≤ B2 * ‖y‖ * ‖y‖ := this
    _ = B2 * ‖y‖ ^ 2 := by ring
lemma jump_integrand_le {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2)| ≤ 8 * B * wt y := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x).1
  have hD1 : |fderiv ℝ f x y| ≤ B * ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hB x).2.1 (norm_nonneg _))
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hw0 := wt_nonneg y
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · have hT := taylor1 hf (fun x => (hB x).2.2) x y
    have e : f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2) =
        (f (x + y) - f x - fderiv ℝ f x y) + fderiv ℝ f x y * wt y := by
      unfold wt; field_simp; ring
    rw [e]
    have h2 := sq_le_two_wt hy
    have h3 : |fderiv ℝ f x y * wt y| ≤ B * wt y := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_right (hD1.trans (by nlinarith [norm_nonneg y])) hw0
    calc _ ≤ |f (x + y) - f x - fderiv ℝ f x y| + |fderiv ℝ f x y * wt y| := abs_add_le _ _
      _ ≤ B * ‖y‖ ^ 2 + B * wt y := add_le_add hT h3
      _ ≤ B * (2 * wt y) + B * wt y := by gcongr
      _ ≤ 8 * B * wt y := by nlinarith
  · have hw := half_le_wt hy.le
    have h1 : |fderiv ℝ f x y / (1 + ‖y‖ ^ 2)| ≤ B := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      refine hD1.trans ?_
      nlinarith [sq_nonneg (‖y‖ - 1)]
    calc _ ≤ |f (x + y)| + |f x| + |fderiv ℝ f x y / (1 + ‖y‖ ^ 2)| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ B + B + B := add_le_add (add_le_add (hB _).1 (hB _).1) h1
      _ ≤ 8 * B * wt y := by nlinarith
structure NuHyp (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  fin : ∀ z, Integrable (wt : EuclideanSpace ℝ (Fin d) → ℝ) (ν z)
  meas : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
    Measurable (fun z => ∫ y in Γ, wt y ∂(ν z))
  bdd : ∃ M : ℝ, ∀ z, ∫ y, wt y ∂(ν z) ≤ M
noncomputable def kerW {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : NuHyp ν) : ProbabilityTheory.Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun z => (ν z).withDensity (fun y => ((wt y).toNNReal : ℝ≥0∞)), by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    have : (fun z => (ν z).withDensity (fun y => ((wt y).toNNReal : ℝ≥0∞)) s) =
        fun z => ENNReal.ofReal (∫ y in s, wt y ∂(ν z)) := by
      funext z
      rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal (hν.fin z).integrableOn
        (Eventually.of_forall fun y => wt_nonneg y)]
      rfl
    rw [this]
    exact ENNReal.measurable_ofReal.comp (hν.meas s hs)⟩
lemma kerW_apply {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : NuHyp ν) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    kerW hν z = (ν z).withDensity (fun y => ((wt y).toNNReal : ℝ≥0∞)) := rfl
instance {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : NuHyp ν) : ProbabilityTheory.IsFiniteKernel (kerW hν) := by
  obtain ⟨M, hM⟩ := hν.bdd
  refine ⟨⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, fun z => ?_⟩⟩
  rw [kerW_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  show ∫⁻ a, ENNReal.ofReal (wt a) ∂ν z ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (hν.fin z) (Eventually.of_forall fun y => wt_nonneg y)]
  exact ENNReal.ofReal_le_ofReal (hM z)
lemma integral_eq_kerW {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : NuHyp ν) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) {G : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hG : ∀ y, |G y| ≤ K * wt y) :
    ∫ y, G y ∂(ν z) = ∫ y, G y / wt y ∂(kerW hν z) := by
  rw [kerW_apply, integral_withDensity_eq_integral_smul (continuous_wt.measurable.real_toNNReal)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (wt_nonneg y), smul_eq_mul]
  rcases eq_or_ne (wt y) 0 with h | h
  · have : G y = 0 := by have := hG y; rw [h, mul_zero] at this; exact abs_nonpos_iff.1 this
    rw [h, this]; simp
  · field_simp
lemma measurable_jump {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : NuHyp ν) {P : Type*} [MeasurableSpace P] {ζ : P → ℝ≥0 × EuclideanSpace ℝ (Fin d)}
    (hζ : Measurable ζ) {G : P → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : Measurable (Function.uncurry G)) {K : ℝ} (hGb : ∀ p y, |G p y| ≤ K * wt y) :
    Measurable (fun p => ∫ y, G p y ∂(ν (ζ p))) := by
  have e : (fun p => ∫ y, G p y ∂(ν (ζ p))) =
      fun p => ∫ y, G p y / wt y ∂((kerW hν).comap ζ hζ p) := by
    funext p
    rw [ProbabilityTheory.Kernel.comap_apply]
    exact integral_eq_kerW hν (ζ p) (hGb p)
  rw [e]
  have hm : Measurable (Function.uncurry fun p y => G p y / wt y) :=
    hG.div (continuous_wt.measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right).measurable
lemma integrable_jump {m : Measure (EuclideanSpace ℝ (Fin d))} (hm : Integrable (wt : EuclideanSpace ℝ (Fin d) → ℝ) m)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : AEStronglyMeasurable G m) {K : ℝ}
    (hGb : ∀ y, |G y| ≤ K * wt y) : Integrable G m :=
  Integrable.mono' (hm.const_mul K) hG (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact hGb y)
lemma abs_integral_jump_le {m : Measure (EuclideanSpace ℝ (Fin d))}
    (hm : Integrable (wt : EuclideanSpace ℝ (Fin d) → ℝ) m) {G : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hGb : ∀ y, |G y| ≤ K * wt y) :
    |∫ y, G y ∂m| ≤ K * ∫ y, wt y ∂m := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hm.const_mul K) (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact hGb y)
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace LevyKS
open EthierKurtz
variable {d : ℕ}
structure CoefHyp
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (M : ℝ) : Prop where
  ha : Measurable a
  hb : Measurable b
  bd : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M
  hν : NuHyp ν
  nbd : ∀ z, ∫ y, wt y ∂(ν z) ≤ M
lemma CoefHyp.M_nonneg {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
    (h : CoefHyp a b ν M) : 0 ≤ M := (norm_nonneg _).trans (h.bd (0, 0)).1
noncomputable def Gen
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  levyTypeOperator a b ν f z.1 z.2
lemma Gen_eq
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    Gen a b ν f z = Lop (a z) (b z) (fderiv ℝ f z.2) (fderiv ℝ (fderiv ℝ f) z.2) +
      jumpOp (ν z) f z.2 := by
  unfold Gen; rw [levyTypeOperator_eq, diffOp_eq _ _ hf]
lemma abs_Gen_le
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
    (hc : CoefHyp a b ν M) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    |Gen a b ν f z| ≤ ((d : ℝ) ^ 2 / 2) * M * B + B * M + 8 * B * M := by
  have hM := hc.M_nonneg
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  rw [Gen_eq a b ν hf]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_Lop_le _ _ _ _).trans ?_
    have h1 := (hc.bd z).1; have h2 := (hc.bd z).2
    have h3 := (hB z.2).2.1; have h4 := (hB z.2).2.2
    have : ((d : ℝ) ^ 2 / 2) * ‖a z‖ * ‖fderiv ℝ (fderiv ℝ f) z.2‖ ≤ ((d : ℝ) ^ 2 / 2) * M * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h4 (by positivity) (by positivity)
    have : ‖fderiv ℝ f z.2‖ * ‖b z‖ ≤ B * M := mul_le_mul h3 h2 (norm_nonneg _) hB0
    linarith
  · unfold jumpOp
    refine (abs_integral_jump_le (hc.hν.fin z) (jump_integrand_le hf hB z.2)).trans ?_
    exact mul_le_mul_of_nonneg_left (hc.nbd z) (by positivity)
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace LevyKS
open EthierKurtz
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
lemma measurable_comp_path {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) {ρ : ℝ × Ω → ℝ} (hρ : Measurable ρ) :
    Measurable (fun p : ℝ × Ω => X (ρ p).toNNReal p.2) :=
  hXm.comp ((measurable_real_toNNReal.comp hρ).prodMk measurable_snd)
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace LevyKS
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
noncomputable def Lam (lam : ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ w, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)) ∂P
structure BM (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ) : Prop where
  meas : Measurable φ
  bound : ∀ z, |φ z| ≤ C
lemma BM.nonneg {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (h : BM φ C) : 0 ≤ C :=
  (abs_nonneg _).trans (h.bound 0)
lemma expInt {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    IntegrableOn (fun r : ℝ => C * Real.exp (-(lam * r))) (Set.Ioi 0) := by
  have := (integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0)
  refine IntegrableOn.congr_fun (this.const_mul C) (fun r _ => ?_) measurableSet_Ioi
  ring_nf
lemma integral_expInt {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), C * Real.exp (-(lam * r)) = C / lam := by
  rw [integral_const_mul]
  have := integral_exp_mul_Ioi (a := -lam) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at this
  have e : (fun r => Real.exp (-(lam * r))) = fun r => Real.exp (-lam * r) := by
    funext r; ring_nf
  simp only [e] at *
  rw [this]; field_simp
section
variable {lam : ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
lemma measurable_integrand (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × Ω => Real.exp (-(lam * p.1)) * φ (p.1, X p.1.toNNReal p.2)) :=
  (Real.measurable_exp.comp ((measurable_const.mul measurable_fst).neg)).mul
    (hφ.comp (measurable_fst.prodMk (measurable_comp_path hXm measurable_fst)))
lemma inner_integrable (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) (w : Ω) :
    IntegrableOn (fun t => Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)) (Set.Ioi 0) := by
  refine Integrable.mono' (expInt hlam C)
    (((measurable_integrand hXm hφ.meas).comp (measurable_id.prodMk measurable_const)
      ).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hφ.bound _) (Real.exp_pos _).le
lemma inner_bound (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) (w : Ω) :
    |∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)| ≤ C / lam := by
  rw [← integral_expInt hlam C, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (inner_integrable hlam hXm hφ w).norm (expInt hlam C) measurableSet_Ioi (fun t _ => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hφ.bound _) (Real.exp_pos _).le
lemma inner_meas (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun w => ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)) := by
  have hsm : StronglyMeasurable (Function.uncurry fun t w =>
      Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)) :=
    (measurable_integrand hXm hφ).stronglyMeasurable
  exact (hsm.integral_prod_left (μ := volume.restrict (Set.Ioi 0))).measurable
variable {P : Measure Ω} [IsProbabilityMeasure P]
lemma outer_integrable (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) :
    Integrable (fun w => ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)) P :=
  Integrable.of_bound (inner_meas hXm hφ.meas).aestronglyMeasurable (C / lam)
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact inner_bound hlam hXm hφ w)
lemma abs_Lam_le (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) :
    |Lam lam P X φ| ≤ C / lam := by
  unfold Lam
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C / lam) (Eventually.of_forall fun w => ?_)
    ).trans (by simp)
  rw [Real.norm_eq_abs]; exact inner_bound hlam hXm hφ w
lemma Lam_add (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C) (hψ : BM ψ D) :
    Lam lam P X (fun z => φ z + ψ z) = Lam lam P X φ + Lam lam P X ψ := by
  unfold Lam
  rw [← integral_add (outer_integrable hlam hXm hφ) (outer_integrable hlam hXm hψ)]
  congr 1; funext w
  rw [← integral_add (inner_integrable hlam hXm hφ w) (inner_integrable hlam hXm hψ w)]
  congr 1; funext t; ring
lemma Lam_smul (c : ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    Lam lam P X (fun z => c * φ z) = c * Lam lam P X φ := by
  unfold Lam
  rw [← integral_const_mul]
  congr 1; funext w
  rw [← integral_const_mul]
  congr 1; funext t; ring
lemma Lam_sub (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C) (hψ : BM ψ D) :
    Lam lam P X (fun z => φ z - ψ z) = Lam lam P X φ - Lam lam P X ψ := by
  have hψ' : BM (fun z => (-1) * ψ z) D :=
    ⟨measurable_const.mul hψ.meas, fun z => by rw [abs_mul]; simpa using hψ.bound z⟩
  have := Lam_add (P := P) hlam hXm hφ hψ'
  rw [Lam_smul] at this
  convert this using 2
  · funext z; ring
  · ring
lemma Lam_mono (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C) (hψ : BM ψ D)
    (hle : ∀ z, φ z ≤ ψ z) : Lam lam P X φ ≤ Lam lam P X ψ := by
  unfold Lam
  refine integral_mono (outer_integrable hlam hXm hφ) (outer_integrable hlam hXm hψ) (fun w => ?_)
  refine setIntegral_mono_on (inner_integrable hlam hXm hφ w) (inner_integrable hlam hXm hψ w)
    measurableSet_Ioi (fun t _ => ?_)
  exact mul_le_mul_of_nonneg_left (hle _) (Real.exp_pos _).le
lemma abs_Lam_le_Lam (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C) (hψ : BM ψ D)
    (hle : ∀ z, |φ z| ≤ ψ z) : |Lam lam P X φ| ≤ Lam lam P X ψ := by
  rw [abs_le]
  constructor
  · have hn : BM (fun z => (-1) * φ z) C :=
      ⟨measurable_const.mul hφ.meas, fun z => by rw [abs_mul]; simpa using hφ.bound z⟩
    have := Lam_mono (P := P) hlam hXm hn hψ (fun z => by have := hle z; rw [abs_le] at this; linarith)
    rw [Lam_smul] at this; linarith
  · exact Lam_mono hlam hXm hφ hψ (fun z => (le_abs_self _).trans (hle z))
end
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace LevyKS
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
def shiftf (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ (z.1, z.2 + y)
lemma BM.shift {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (h : BM φ C)
    (y : EuclideanSpace ℝ (Fin d)) : BM (shiftf φ y) C :=
  ⟨h.meas.comp (measurable_fst.prodMk (measurable_snd.add_const y)), fun z => h.bound _⟩
section
variable {lam : ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
  [IsProbabilityMeasure P]
lemma measurable_Lam_shift (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun y => Lam lam P X (shiftf φ y)) := by
  have hF : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × ℝ =>
      Real.exp (-(lam * q.2)) * φ (q.2, X q.2.toNNReal q.1.2 + q.1.1)) := by
    have hX' : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × ℝ => X q.2.toNNReal q.1.2) :=
      hXm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    exact (Real.measurable_exp.comp ((measurable_const.mul measurable_snd).neg)).mul
      (hφ.comp (measurable_snd.prodMk (hX'.add (measurable_fst.comp measurable_fst))))
  have hG : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × Ω =>
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * φ (t, X t.toNNReal q.2 + q.1)) :=
    hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioi 0))
  have hH := hG.integral_prod_right' (ν := P)
  unfold Lam shiftf
  exact hH.measurable
noncomputable def Ld (lam : ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ y, ρ y * Lam lam P X (shiftf φ y)
variable {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
lemma Ld_integrable (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hρ : Integrable ρ) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) :
    Integrable (fun y => ρ y * Lam lam P X (shiftf φ y)) := by
  refine hρ.mul_bdd (c := C / lam) ?_ (Eventually.of_forall fun y => ?_)
  · exact (measurable_Lam_shift hXm hφ.meas).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact abs_Lam_le hlam hXm (hφ.shift y)
lemma Ld_add (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hρ : Integrable ρ) {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C)
    (hψ : BM ψ D) :
    Ld lam P X ρ (fun z => φ z + ψ z) = Ld lam P X ρ φ + Ld lam P X ρ ψ := by
  unfold Ld
  rw [← integral_add (Ld_integrable hlam hXm hρ hφ) (Ld_integrable hlam hXm hρ hψ)]
  congr 1; funext y
  have := Lam_add (P := P) hlam hXm (hφ.shift y) (hψ.shift y)
  have e : shiftf (fun z => φ z + ψ z) y = fun z => shiftf φ y z + shiftf ψ y z := rfl
  rw [e, this]; ring
lemma Ld_smul (c : ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    Ld lam P X ρ (fun z => c * φ z) = c * Ld lam P X ρ φ := by
  unfold Ld
  rw [← integral_const_mul]
  congr 1; funext y
  have := Lam_smul (lam := lam) (P := P) (X := X) c (shiftf φ y)
  have e : shiftf (fun z => c * φ z) y = fun z => c * shiftf φ y z := rfl
  rw [e, this]; ring
lemma Ld_sub (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hρ : Integrable ρ) {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C)
    (hψ : BM ψ D) :
    Ld lam P X ρ (fun z => φ z - ψ z) = Ld lam P X ρ φ - Ld lam P X ρ ψ := by
  have hψ' : BM (fun z => (-1) * ψ z) D :=
    ⟨measurable_const.mul hψ.meas, fun z => by rw [abs_mul]; simpa using hψ.bound z⟩
  have := Ld_add (P := P) hlam hXm hρ hφ hψ'
  rw [Ld_smul] at this
  convert this using 2
  · funext z; ring
  · ring
end
lemma path_holder {p q : ℝ} (hpq : p.HolderConjugate q) {lam : ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Measurable ρ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y, ‖ρ y‖ₑ * (‖Real.exp (-(lam * t))‖ₑ * ‖φ (t, x t + y)‖ₑ) ≤
      ((∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q) * ∫⁻ y, ‖ρ y‖ₑ ^ q) ^ (1 / q) *
      (∫⁻ z, ‖φ z‖ₑ ^ p) ^ (1 / p) := by
  set μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  have htr : ∀ t, ∫⁻ y, ‖ρ y‖ₑ * (‖Real.exp (-(lam * t))‖ₑ * ‖φ (t, x t + y)‖ₑ) =
      ∫⁻ y, (‖Real.exp (-(lam * t))‖ₑ * ‖ρ (y - x t)‖ₑ) * ‖φ (t, y)‖ₑ := by
    intro t
    rw [← lintegral_add_right_eq_self (fun y => (‖Real.exp (-(lam * t))‖ₑ * ‖ρ (y - x t)‖ₑ) *
      ‖φ (t, y)‖ₑ) (x t)]
    congr 1; funext y
    simp only [add_sub_cancel_right, add_comm (x t) y]
    ring
  simp_rw [htr]
  have hG : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      ‖Real.exp (-(lam * z.1))‖ₑ * ‖ρ (z.2 - x z.1)‖ₑ) := by
    fun_prop
  have hF : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖φ z‖ₑ) := hφ.enorm
  have hprod : ∫⁻ t, (∫⁻ y, (‖Real.exp (-(lam * t))‖ₑ * ‖ρ (y - x t)‖ₑ) * ‖φ (t, y)‖ₑ) ∂μ =
      ∫⁻ z, ‖φ z‖ₑ * (‖Real.exp (-(lam * z.1))‖ₑ * ‖ρ (z.2 - x z.1)‖ₑ) ∂(μ.prod volume) := by
    rw [lintegral_prod (f := fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      ‖φ z‖ₑ * (‖Real.exp (-(lam * z.1))‖ₑ * ‖ρ (z.2 - x z.1)‖ₑ)) (hF.mul hG).aemeasurable]
    congr 1; funext t; congr 1; funext y; ring
  rw [hprod]
  have hq0 : (0:ℝ) ≤ q := hpq.symm.nonneg
  have hK : ∫⁻ z, (‖Real.exp (-(lam * z.1))‖ₑ * ‖ρ (z.2 - x z.1)‖ₑ) ^ q ∂(μ.prod volume) =
      (∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q) * ∫⁻ y, ‖ρ y‖ₑ ^ q := by
    rw [lintegral_prod (f := fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      (‖Real.exp (-(lam * z.1))‖ₑ * ‖ρ (z.2 - x z.1)‖ₑ) ^ q) (hG.pow_const q).aemeasurable]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
    rw [← lintegral_mul_const _ (by fun_prop)]
    congr 1; funext t
    rw [lintegral_const_mul' _ _ (by simp)]
    congr 1
    exact lintegral_sub_right_eq_self (fun y => ‖ρ y‖ₑ ^ q) (x t)
  have hP : ∫⁻ z, ‖φ z‖ₑ ^ p ∂(μ.prod volume) ≤ ∫⁻ z, ‖φ z‖ₑ ^ p := by
    rw [lintegral_prod _ (hF.pow_const p).aemeasurable, Measure.volume_eq_prod,
      lintegral_prod _ (hF.pow_const p).aemeasurable]
    exact setLIntegral_le_lintegral _ _
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod volume) hpq hF.aemeasurable hG.aemeasurable
  simp only [Pi.mul_apply] at hH
  refine hH.trans ?_
  rw [hK, mul_comm]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hP (by simp [hpq.pos.le])) _
lemma Ld_apriori {p q : ℝ} (hpq : p.HolderConjugate q) {lam : ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρm : Measurable ρ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) :
    ‖Ld lam P X ρ φ‖ₑ ≤
      ((∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q) * ∫⁻ y, ‖ρ y‖ₑ ^ q) ^ (1 / q) *
      (∫⁻ z, ‖φ z‖ₑ ^ p) ^ (1 / p) := by
  set K := ((∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q) *
    ∫⁻ y, ‖ρ y‖ₑ ^ q) ^ (1 / q) * (∫⁻ z, ‖φ z‖ₑ ^ p) ^ (1 / p) with hK
  set A : EuclideanSpace ℝ (Fin d) → Ω → ℝ → ℝ≥0∞ := fun y w t =>
    ‖Real.exp (-(lam * t))‖ₑ * ‖φ (t, X t.toNNReal w + y)‖ₑ with hA
  have hAm : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × ℝ => A q.1.1 q.1.2 q.2) := by
    have hX' : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × ℝ => X q.2.toNNReal q.1.2) :=
      hXm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    refine (Measurable.enorm ?_).mul (hφ.meas.comp (measurable_snd.prodMk
      (hX'.add (measurable_fst.comp measurable_fst)))).enorm
    exact Real.measurable_exp.comp ((measurable_const.mul measurable_snd).neg)
  have hLam : ∀ y, ‖Lam lam P X (shiftf φ y)‖ₑ ≤ ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), A y w t) ∂P := by
    intro y
    unfold Lam
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1; funext t
    simp only [hA, shiftf, enorm_mul]
  have h1 : ‖Ld lam P X ρ φ‖ₑ ≤ ∫⁻ y, ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), ‖ρ y‖ₑ * A y w t) ∂P := by
    unfold Ld
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul]
    refine (mul_le_mul_right (hLam y) _).trans (le_of_eq ?_)
    rw [← lintegral_const_mul' _ _ (by simp)]
    congr 1; funext w
    rw [← lintegral_const_mul' _ _ (by simp)]
  have hm2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × Ω =>
      ∫⁻ t in Set.Ioi (0 : ℝ), ‖ρ q.1‖ₑ * A q.1 q.2 t) :=
    ((hρm.comp (measurable_fst.comp measurable_fst)).enorm.mul hAm).lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun y w => ∫⁻ t in Set.Ioi (0 : ℝ), ‖ρ y‖ₑ * A y w t)
    hm2.aemeasurable] at h1
  refine h1.trans ?_
  have hw : ∀ w, ∫⁻ y, ∫⁻ t in Set.Ioi (0 : ℝ), ‖ρ y‖ₑ * A y w t ≤ K := by
    intro w
    rw [lintegral_lintegral_swap]
    · exact path_holder hpq hρm hφ.meas (hXm.comp ((measurable_real_toNNReal).prodMk
        measurable_const))
    · have hm3 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ => ‖ρ q.1‖ₑ * A q.1 w q.2) :=
        (hρm.comp measurable_fst).enorm.mul (hAm.comp ((measurable_fst.prodMk measurable_const).prodMk
          measurable_snd))
      exact hm3.aemeasurable
  refine (lintegral_mono hw).trans ?_
  simp
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyKS
variable {d : ℕ}
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyKS
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
section
variable {lam : ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
  [IsProbabilityMeasure P]
noncomputable def LamE (lam : ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) * φ (t, X t.toNNReal w))) ∂P
lemma Lam_eq_LamE (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) (hφ0 : ∀ z, 0 ≤ φ z) :
    Lam lam P X φ = (LamE lam P X φ).toReal := by
  unfold Lam LamE
  have hin : ∀ w, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * φ (t, X t.toNNReal w) =
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) * φ (t, X t.toNNReal w))).toReal := by
    intro w
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t =>
      mul_nonneg (Real.exp_pos _).le (hφ0 _)) (inner_integrable hlam hXm hφ w).aestronglyMeasurable
  simp_rw [hin]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => ENNReal.toReal_nonneg)]
  · congr 1
    refine lintegral_congr fun w => ?_
    refine ENNReal.ofReal_toReal ?_
    have := (inner_integrable hlam hXm hφ w)
    exact ne_of_lt ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t =>
      mul_nonneg (Real.exp_pos _).le (hφ0 _))).1 this.2)
  · have : ∀ w, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) *
        φ (t, X t.toNNReal w))).toReal =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * φ (t, X t.toNNReal w) := fun w => (hin w).symm
    simp_rw [this]
    exact (inner_meas hXm hφ.meas).aestronglyMeasurable
lemma LamE_le_liminf (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hψ : LowerSemicontinuous ψ) (hψm : Measurable ψ) :
    LamE lam P X ψ ≤ liminf (fun y => LamE lam P X (shiftf ψ y)) (𝓝 0) := by
  unfold LamE
  have hpt : ∀ w t, ENNReal.ofReal (Real.exp (-(lam * t)) * ψ (t, X t.toNNReal w)) ≤
      liminf (fun y => ENNReal.ofReal (Real.exp (-(lam * t)) *
        shiftf ψ y (t, X t.toNNReal w))) (𝓝 0) := by
    intro w t
    set e := Real.exp (-(lam * t)) with he
    have hG : Continuous (fun s : ℝ => ENNReal.ofReal (e * s)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    have hGm : Monotone (fun s : ℝ => ENNReal.ofReal (e * s)) := fun s s' h =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
    have hsh : Continuous (fun y : EuclideanSpace ℝ (Fin d) => (t, X t.toNNReal w + y)) := by
      fun_prop
    have hl := (hG.comp_lowerSemicontinuous (hψ.comp hsh) hGm).le_liminf 0
    simpa [Function.comp_def, shiftf] using hl
  have hmeas : ∀ y, Measurable (fun p : ℝ × Ω => ENNReal.ofReal (Real.exp (-(lam * p.1)) *
      shiftf ψ y (p.1, X p.1.toNNReal p.2))) := by
    intro y
    exact ENNReal.measurable_ofReal.comp (measurable_integrand hXm
      (hψm.comp (measurable_fst.prodMk (measurable_snd.add_const y))))
  calc ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) *
        ψ (t, X t.toNNReal w))) ∂P
      ≤ ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), liminf (fun y => ENNReal.ofReal (Real.exp (-(lam * t)) *
        shiftf ψ y (t, X t.toNNReal w))) (𝓝 0)) ∂P :=
        lintegral_mono fun w => lintegral_mono fun t => hpt w t
    _ ≤ ∫⁻ w, liminf (fun y => ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) *
        shiftf ψ y (t, X t.toNNReal w))) (𝓝 0) ∂P := by
        refine lintegral_mono fun w => lintegral_liminf_le' fun y => ?_
        exact ((hmeas y).comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ ≤ _ := by
        refine lintegral_liminf_le' fun y => ?_
        exact ((hmeas y).lintegral_prod_left').aemeasurable
lemma LamE_le (hlam : 0 < lam) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) :
    LamE lam P X φ ≤ ENNReal.ofReal (C / lam) := by
  unfold LamE
  have hin : ∀ w, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) *
      φ (t, X t.toNNReal w)) ≤ ENNReal.ofReal (C / lam) := by
    intro w
    rw [← integral_expInt hlam C, ofReal_integral_eq_lintegral_ofReal (expInt hlam C)
      (Eventually.of_forall fun t => mul_nonneg hφ.nonneg (Real.exp_pos _).le)]
    refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hφ.bound _)) (Real.exp_pos _).le
  refine (lintegral_mono hin).trans ?_
  simp
lemma Lam_nonneg (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) (hφ0 : ∀ z, 0 ≤ φ z) :
    0 ≤ Lam lam P X φ := by
  rw [Lam_eq_LamE hlam hXm hφ hφ0]; exact ENNReal.toReal_nonneg
theorem Lam_le_of_Ld (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hψ : LowerSemicontinuous ψ) (hψB : BM ψ B)
    (hψ0 : ∀ z, 0 ≤ ψ z) {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ∀ n, Integrable (ρ n))
    (hρ0 : ∀ n y, 0 ≤ ρ n y) (hρ1 : ∀ n, ∫ y, ρ n y = 1)
    (hρs : ∀ (n : ℕ) y, ((n : ℝ) + 1)⁻¹ ≤ ‖y‖ → ρ n y = 0) {A : ℝ}
    (hA : ∀ n, Ld lam P X (ρ n) ψ ≤ A) : Lam lam P X ψ ≤ A := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      Lam lam P X ψ - η ≤ Lam lam P X (shiftf ψ y) := by
    by_cases hc : Lam lam P X ψ - η ≤ 0
    · exact Eventually.of_forall fun y => hc.trans
        (Lam_nonneg hlam hXm (hψB.shift y) (fun z => hψ0 _))
    · replace hc := not_le.1 hc
      have h1 : ENNReal.ofReal (Lam lam P X ψ - η) < LamE lam P X ψ := by
        rw [Lam_eq_LamE hlam hXm hψB hψ0] at hc ⊢
        refine lt_of_lt_of_le ?_ ENNReal.ofReal_toReal_le
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      have h2 := eventually_lt_of_lt_liminf (lt_of_lt_of_le h1
        (LamE_le_liminf hXm hψ hψB.meas))
      filter_upwards [h2] with y hy
      have hfin : LamE lam P X (shiftf ψ y) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (LamE_le hlam (hψB.shift y))
      rw [Lam_eq_LamE hlam hXm (hψB.shift y) (fun z => hψ0 _)]
      exact ((ENNReal.ofReal_lt_iff_lt_toReal hc.le hfin).1 hy).le
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have key : Lam lam P X ψ - η ≤ Ld lam P X (ρ n) ψ := by
    unfold Ld
    calc Lam lam P X ψ - η = ∫ y, ρ n y * (Lam lam P X ψ - η) := by
          rw [integral_mul_const, hρ1, one_mul]
      _ ≤ ∫ y, ρ n y * Lam lam P X (shiftf ψ y) := by
          refine integral_mono ((hρ n).mul_const _) (Ld_integrable hlam hXm (hρ n) hψB)
            (fun y => ?_)
          by_cases hy : ((n : ℝ) + 1)⁻¹ ≤ ‖y‖
          · simp [hρs n y hy]
          · replace hy := not_le.1 hy
            refine mul_le_mul_of_nonneg_left (hball y ?_) (hρ0 n y)
            rw [Metric.mem_ball, dist_zero_right]
            refine hy.trans ?_
            simpa [one_div] using hn
  linarith [hA n]
end
theorem exists_lsc_above {p : ℝ} (hp : 1 ≤ p) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hφ : BM φ B) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, LowerSemicontinuous ψ ∧ BM ψ B ∧ (∀ z, 0 ≤ ψ z) ∧
      (∀ z, |φ z| ≤ ψ z) ∧ eLpNorm ψ (ENNReal.ofReal p) volume ≤
        eLpNorm φ (ENNReal.ofReal p) volume + ENNReal.ofReal η := by
  have hp0 : 0 < p := by linarith
  have hB : 0 ≤ B := hφ.nonneg
  set f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z => ‖φ z‖ₑ ^ p with hf
  have hfm : Measurable f := hφ.meas.enorm.pow_const p
  obtain ⟨g, hfg, hglsc, hgint⟩ := exists_le_lowerSemicontinuous_lintegral_ge
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) f hfm
    (ε := ENNReal.ofReal (η ^ p)) (by simp; positivity)
  set c : ℝ≥0∞ := ENNReal.ofReal (B ^ p) with hc
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set m : ℝ≥0∞ → ℝ := fun x => (ENNReal.truncateToReal c x) ^ p⁻¹ with hm
  have hmc : Continuous m :=
    (Real.continuous_rpow_const (by positivity)).comp (ENNReal.continuous_truncateToReal hctop)
  have hmm : Monotone m := fun x y h =>
    Real.rpow_le_rpow ENNReal.truncateToReal_nonneg (ENNReal.monotone_truncateToReal hctop h)
      (by positivity)
  have hψlsc : LowerSemicontinuous (m ∘ g) := hmc.comp_lowerSemicontinuous hglsc hmm
  have hm0 : ∀ x, 0 ≤ m x := fun x => Real.rpow_nonneg ENNReal.truncateToReal_nonneg _
  have hmp : ∀ x, (m x) ^ p = ENNReal.truncateToReal c x := fun x =>
    Real.rpow_inv_rpow ENNReal.truncateToReal_nonneg hp0.ne'
  have hmB : ∀ x, m x ≤ B := by
    intro x
    have h1 : ENNReal.truncateToReal c x ≤ B ^ p := by
      refine (ENNReal.truncateToReal_le hctop).trans ?_
      rw [hc, ENNReal.toReal_ofReal (by positivity)]
    calc m x ≤ (B ^ p) ^ p⁻¹ :=
          Real.rpow_le_rpow ENNReal.truncateToReal_nonneg h1 (by positivity)
      _ = B := Real.rpow_rpow_inv hB hp0.ne'
  refine ⟨m ∘ g, hψlsc, ⟨hψlsc.measurable, fun z => ?_⟩, fun z => hm0 _, fun z => ?_, ?_⟩
  · rw [Function.comp_apply, abs_of_nonneg (hm0 _)]; exact hmB _
  ·
    have habs : ENNReal.ofReal (|φ z| ^ p) ≤ min c (g z) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.enorm_eq_ofReal_abs]
      refine le_min ?_ (hfg z)
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hφ.bound z) hp0.le)
    have hmin : min c (g z) ≠ ⊤ := ne_top_of_le_ne_top hctop (min_le_left _ _)
    have h2 : |φ z| ^ p ≤ ENNReal.truncateToReal c (g z) :=
      (ENNReal.ofReal_le_iff_le_toReal hmin).1 habs
    calc |φ z| = (|φ z| ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (abs_nonneg _) hp0.ne').symm
      _ ≤ (ENNReal.truncateToReal c (g z)) ^ p⁻¹ :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
  ·
    have hpp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
    have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpp0 ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hpp0 ENNReal.ofReal_ne_top, hpt]
    have hpt' : ∀ z, ‖(m ∘ g) z‖ₑ ^ p ≤ g z := by
      intro z
      rw [Function.comp_apply, Real.enorm_eq_ofReal (hm0 _),
        ENNReal.ofReal_rpow_of_nonneg (hm0 _) hp0.le, hmp]
      unfold ENNReal.truncateToReal
      rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top hctop (min_le_left _ _))]
      exact min_le_right _ _
    calc (∫⁻ z, ‖(m ∘ g) z‖ₑ ^ p) ^ (1 / p) ≤ ((∫⁻ z, f z) + ENNReal.ofReal (η ^ p)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow ((lintegral_mono hpt').trans hgint) (by positivity)
      _ ≤ (∫⁻ z, f z) ^ (1 / p) + (ENNReal.ofReal (η ^ p)) ^ (1 / p) :=
          ENNReal.rpow_add_le_add_rpow (p := 1 / p) _ _ (by positivity) (by
            rw [div_le_one hp0]; exact hp)
      _ = (∫⁻ z, ‖φ z‖ₑ ^ p) ^ (1 / p) + ENNReal.ofReal η := by
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
            Real.rpow_rpow_inv hη.le hp0.ne']
noncomputable def mollBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨((n : ℝ) + 1)⁻¹ / 2, ((n : ℝ) + 1)⁻¹, by positivity, by
    have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith⟩
noncomputable def moll (n : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := (mollBump n).normed volume
lemma moll_integrable (n : ℕ) : Integrable (moll (d := d) n) := (mollBump n).integrable_normed
lemma moll_measurable (n : ℕ) : Measurable (moll (d := d) n) :=
  (mollBump n).continuous_normed.measurable
lemma moll_nonneg (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ moll n y :=
  (mollBump n).nonneg_normed y
lemma moll_integral [NeZero d] (n : ℕ) : ∫ y, moll (d := d) n y = 1 :=
  (mollBump n).integral_normed
lemma moll_support (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) (hy : ((n : ℝ) + 1)⁻¹ ≤ ‖y‖) :
    moll n y = 0 := by
  have h := (mollBump (d := d) n).support_normed_eq (μ := volume)
  by_contra hne
  have hmem : y ∈ Function.support (moll (d := d) n) := hne
  unfold moll at hmem
  rw [h, Metric.mem_ball, dist_zero_right] at hmem
  exact absurd hy (not_le.2 (by simpa [mollBump] using hmem))
lemma moll_lintegral {q : ℝ} (hq : 0 < q) (n : ℕ) :
    ∫⁻ y, ‖moll (d := d) n y‖ₑ ^ q ≠ ⊤ := by
  have hmem : MemLp (moll (d := d) n) (ENNReal.ofReal q) volume :=
    (mollBump n).continuous_normed.memLp_of_hasCompactSupport (mollBump n).hasCompactSupport_normed
  have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hq)
    ENNReal.ofReal_ne_top).1 hmem.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hq.le] at h
  exact h.ne
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyKS
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
lemma expq_finite {lam q : ℝ} (hlam : 0 < lam) (hq : 1 ≤ q) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q ≠ ⊤ := by
  have h1 : ∀ t ∈ Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q ≤ ‖1 * Real.exp (-(lam * t))‖ₑ := by
    intro t ht
    rw [one_mul]
    refine ENNReal.rpow_le_self_of_le_one ?_ hq
    rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
    have : 0 < lam * t := mul_pos hlam ht
    linarith
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioi h1)
  exact (expInt hlam 1).2.ne
lemma Ld_bound_real [NeZero d] {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam : 0 < lam)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |Ld lam P X (moll n) φ| ≤ K * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p with hq
  have hq1 : 1 ≤ q := (Real.HolderConjugate.symm hpq).lt.le
  set Kn := ((∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q) *
    ∫⁻ y, ‖moll (d := d) n y‖ₑ ^ q) ^ (1 / q) with hKn
  have hKn : Kn ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (expq_finite hlam hq1) (moll_lintegral (by linarith) n))
  refine ⟨Kn.toReal, ENNReal.toReal_nonneg, fun φ C hφ hfin => ?_⟩
  have h := Ld_apriori (P := P) hpq hXm (moll_measurable n) hφ (lam := lam)
  have hp0 : (0 : ℝ) < p := by linarith
  have he : (∫⁻ z, ‖φ z‖ₑ ^ p) ^ (1 / p) = eLpNorm φ (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
  rw [he] at h
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hKn hfin) h
  rw [ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  exact h2
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyKS
open EthierKurtz
variable {d : ℕ}
noncomputable def D1u (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  fderiv ℝ (fun x => u (z.1, x)) z.2
noncomputable def D2u (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2
noncomputable def dtu (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  fderiv ℝ u z ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
structure GoodU (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  bd : ∀ k : ℕ, k ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ B
lemma norm_inr_le : ‖ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [ContinuousLinearMap.inr_apply, Prod.norm_def]
  simp
lemma slice_iter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ k (fun x => f (t, x)) x‖ ≤ ‖iteratedFDeriv ℝ k f (t, x)‖ := by
  set L := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)) with hL
  have e : (fun x => f (t, x)) = (fun z => f ((t, 0) + z)) ∘ L := by
    funext x; simp [hL]
  have hg : ContDiff ℝ ∞ (fun z => f ((t, 0) + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [e, L.iteratedFDeriv_comp_right hg x (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)),
    iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : (∏ _i : Fin k, ‖L‖) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_inr_le)
  have h2 : (t, (0 : EuclideanSpace ℝ (Fin d))) + L x = (t, x) := by simp [hL]
  rw [h2]
  exact mul_le_of_le_one_right (norm_nonneg _) h1
lemma bd_of_iter {φ : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (h : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    |φ x| ≤ B ∧ ‖fderiv ℝ φ x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ B := by
  refine ⟨?_, ?_, ?_⟩
  · have := h 0 (by norm_num) x; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  · have := h 1 (by norm_num) x; rwa [norm_iteratedFDeriv_one] at this
  · have := h 2 le_rfl x; rwa [← norm_fderiv_fderiv_eq] at this
lemma slice_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × EuclideanSpace ℝ (Fin d) → F} (hf : Differentiable ℝ f) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x => f (t, x)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
  ((hf (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
namespace GoodU
variable {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
lemma B_nonneg (hu : GoodU u B) : 0 ≤ B := (norm_nonneg _).trans (hu.bd 0 (by norm_num) 0)
lemma abs_le (hu : GoodU u B) (z : ℝ × EuclideanSpace ℝ (Fin d)) : |u z| ≤ B := by
  have := hu.bd 0 (by norm_num) z
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
lemma slice_smooth (hu : GoodU u B) (t : ℝ) : ContDiff ℝ ∞ (fun x => u (t, x)) :=
  hu.smooth.comp (contDiff_const.prodMk contDiff_id)
lemma slice_bd (hu : GoodU u B) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |u (t, x)| ≤ B ∧ ‖fderiv ℝ (fun x => u (t, x)) x‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fun x => u (t, x))) x‖ ≤ B :=
  bd_of_iter (fun k hk x => (slice_iter hu.smooth k t x).trans (hu.bd k (by omega) _)) x
lemma dtu_smooth (hu : GoodU u B) : ContDiff ℝ ∞ (dtu u) :=
  (hu.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
lemma dtu_iter (hu : GoodU u B) (k : ℕ) (hk : k ≤ 2) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ k (dtu u) z‖ ≤ B := by
  have hf' : ContDiff ℝ ∞ (fderiv ℝ u) := hu.smooth.fderiv_right (m := ∞) (by simp)
  have h := norm_iteratedFDeriv_clm_apply_const
    (c := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) (x := z) (n := k) hf'.contDiffAt
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  refine h.trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  have hn : ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))‖ = 1 := by simp [Prod.norm_def]
  rw [hn, one_mul]; exact hu.bd (k + 1) (by omega) z
lemma dtu_abs_le (hu : GoodU u B) (z : ℝ × EuclideanSpace ℝ (Fin d)) : |dtu u z| ≤ B := by
  have := hu.dtu_iter 0 (by norm_num) z
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
lemma hasDerivAt_time (hu : GoodU u B) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => u (s, x)) (dtu u (r, x)) r := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
  exact ((hu.smooth.differentiable (by simp)) (r, x)).hasFDerivAt.comp_hasDerivAt r h1
lemma contDiff_D1 (hu : GoodU u B) :
    ContDiff ℝ ∞ (fun z => (fderiv ℝ u z).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) :=
  (hu.smooth.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
lemma D1u_eq (hu : GoodU u B) : D1u u = fun z => (fderiv ℝ u z).comp
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
  funext z; exact slice_fderiv (hu.smooth.differentiable (by simp)) z.1 z.2
lemma D2u_eq (hu : GoodU u B) : D2u u = fun z => (fderiv ℝ (fun z => (fderiv ℝ u z).comp
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) z).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
  funext z
  unfold D2u
  have e : fderiv ℝ (fun x => u (z.1, x)) = fun x => (fun z => (fderiv ℝ u z).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) (z.1, x) := by
    funext x; exact slice_fderiv (hu.smooth.differentiable (by simp)) z.1 x
  rw [e]
  exact slice_fderiv (hu.contDiff_D1.differentiable (by simp)) z.1 z.2
lemma continuous_D1u (hu : GoodU u B) : Continuous (D1u u) := by
  rw [hu.D1u_eq]; exact hu.contDiff_D1.continuous
lemma continuous_D2u (hu : GoodU u B) : Continuous (D2u u) := by
  rw [hu.D2u_eq]
  exact ((hu.contDiff_D1.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const).continuous
lemma shift_eq (y : EuclideanSpace ℝ (Fin d)) :
    shiftf u y = fun z => u (z + ((0 : ℝ), y)) := by
  funext z
  have : z + ((0 : ℝ), y) = (z.1, z.2 + y) := by ext <;> simp
  simp only [shiftf, this]
lemma shift (hu : GoodU u B) (y : EuclideanSpace ℝ (Fin d)) : GoodU (shiftf u y) B where
  smooth := by rw [shift_eq]; exact hu.smooth.comp (contDiff_id.add contDiff_const)
  bd k hk z := by
    rw [shift_eq, iteratedFDeriv_comp_add_right]; exact hu.bd k hk _
lemma D1u_shift (y : EuclideanSpace ℝ (Fin d)) :
    D1u (shiftf u y) = fun z => D1u u (z.1, z.2 + y) := by
  funext z
  unfold D1u shiftf
  exact fderiv_comp_add_right (f := fun x => u (z.1, x)) y
lemma D2u_shift (y : EuclideanSpace ℝ (Fin d)) :
    D2u (shiftf u y) = fun z => D2u u (z.1, z.2 + y) := by
  funext z
  unfold D2u shiftf
  have e : fderiv ℝ (fun x => u (z.1, x + y)) =
      fun x => fderiv ℝ (fun x => u (z.1, x)) (x + y) := by
    funext x; exact fderiv_comp_add_right (f := fun x => u (z.1, x)) y
  simp only [e]
  exact fderiv_comp_add_right (f := fderiv ℝ (fun x => u (z.1, x))) y
lemma dtu_shift (y : EuclideanSpace ℝ (Fin d)) :
    dtu (shiftf u y) = fun z => dtu u (z.1, z.2 + y) := by
  funext z
  unfold dtu
  rw [shift_eq, fderiv_comp_add_right]
  have : z + ((0 : ℝ), y) = (z.1, z.2 + y) := by ext <;> simp
  rw [this]
end GoodU
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyKS
open EthierKurtz
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
noncomputable def GenU
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (q : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Gen a b ν (fun x => u (α, x)) q
noncomputable def Kg (d : ℕ) (M B : ℝ) : ℝ := ((d : ℝ) ^ 2 / 2) * M * B + B * M + 8 * B * M
section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
lemma GenU_eq (hu : GoodU u B) (α : ℝ) (q : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    GenU a b ν u α q = Lop (a q) (b q) (D1u u (α, q.2)) (D2u u (α, q.2)) +
      jumpOp (ν q) (fun x => u (α, x)) q.2 :=
  Gen_eq a b ν ((hu.slice_smooth α).of_le (by exact_mod_cast ENat.LEInfty.out)) q
lemma abs_GenU_le (hc : CoefHyp a b ν M) (hu : GoodU u B) (α : ℝ)
    (q : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : |GenU a b ν u α q| ≤ Kg d M B :=
  abs_Gen_le hc ((hu.slice_smooth α).of_le (by exact_mod_cast ENat.LEInfty.out)) (hu.slice_bd α) q
lemma measurable_GenU (hc : CoefHyp a b ν M) (hu : GoodU u B) :
    Measurable (fun p : ℝ × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) => GenU a b ν u p.1 p.2) := by
  have e : (fun p : ℝ × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) => GenU a b ν u p.1 p.2) =
      fun p => Lop (a p.2) (b p.2) (D1u u (p.1, p.2.2)) (D2u u (p.1, p.2.2)) +
        jumpOp (ν p.2) (fun x => u (p.1, x)) p.2.2 := funext fun p => GenU_eq hu p.1 p.2
  rw [e]
  refine Measurable.add ?_ ?_
  · exact measurable_Lop (hc.ha.comp measurable_snd) (hc.hb.comp measurable_snd)
      (hu.continuous_D1u.measurable.comp (measurable_fst.prodMk measurable_snd.snd))
      (hu.continuous_D2u.measurable.comp (measurable_fst.prodMk measurable_snd.snd))
  · unfold jumpOp
    refine measurable_jump hc.hν measurable_snd
      (G := fun p y => u (p.1, p.2.2 + y) - u (p.1, p.2.2) - D1u u (p.1, p.2.2) y / (1 + ‖y‖ ^ 2))
      ?_ (fun p y => jump_integrand_le ((hu.slice_smooth p.1).of_le
        (by exact_mod_cast ENat.LEInfty.out)) (hu.slice_bd p.1) p.2.2 y)
    have hc1 : Continuous (fun q : (ℝ × (ℝ≥0 × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) =>
        D1u u (q.1.1, q.1.2.2) q.2) :=
      (hu.continuous_D1u.comp (by fun_prop)).clm_apply continuous_snd
    refine Continuous.measurable ?_
    refine ((hu.smooth.continuous.comp (by fun_prop)).sub
      (hu.smooth.continuous.comp (by fun_prop))).sub ?_
    exact hc1.div (by fun_prop) (fun q => by positivity)
lemma measurable_GenU' (hc : CoefHyp a b ν M) (hu : GoodU u B) {P : Type*} [MeasurableSpace P]
    {α' : P → ℝ} {ζ : P → ℝ≥0 × EuclideanSpace ℝ (Fin d)} (hα : Measurable α')
    (hζ : Measurable ζ) : Measurable (fun p => GenU a b ν u (α' p) (ζ p)) := by
  have h := (measurable_GenU hc hu).comp (hα.prodMk hζ)
  exact h
theorem resolvent_identity' {Ω : Type} [MeasurableSpace Ω] (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    (hu : GoodU u B) {lam : ℝ} (hlam : 0 < lam) :
    ∫ w, u (0, X 0 w) ∂P + ∫ w, (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(lam * r)) *
      (dtu u (r, X r.toNNReal w) - lam * u (r, X r.toNNReal w) +
        GenU a b ν u r (r.toNNReal, X r.toNNReal w))) ∂P = 0 := by
  have := EthierKurtz.levy_type_resolvent_identity d a b ν hc.ha hc.hb ⟨M, hc.bd⟩ hc.hν.fin
    hc.hν.meas ⟨M, hc.nbd⟩ μ Ω P X hX u hu.smooth ⟨B, hu.bd⟩ lam hlam
  simpa [GenU, Gen, dtu] using this
end
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyKS
open EthierKurtz
variable {d : ℕ}
lemma abs_Lop_le' (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (D1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (D2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) {H : ℝ}
    (hH : ∀ i j : Fin d, |D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ H) :
    |Lop A v D1 D2| ≤ ((d : ℝ) ^ 2 / 2) * ‖A‖ * H + ‖D1‖ * ‖v‖ := by
  unfold Lop
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have hterm : ∀ i j : Fin d, |(A (EuclideanSpace.single j 1)) i *
        D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖A‖ * H := by
      intro i j
      rw [abs_mul]
      exact mul_le_mul (coord_le A i j) (hH i j) (abs_nonneg _) (norm_nonneg _)
    have hs : |∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single j 1)) i *
        D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        ∑ _i : Fin d, ∑ _j : Fin d, ‖A‖ * H := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    calc 1 / 2 * |_| ≤ 1 / 2 * ((d : ℝ) * ((d : ℝ) * (‖A‖ * H))) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = ((d : ℝ) ^ 2 / 2) * ‖A‖ * H := by ring
  · rw [← Real.norm_eq_abs]; exact D1.le_opNorm v
noncomputable def w0 (ρ : ℝ) : ℝ := ρ ^ 2 / (1 + ρ ^ 2)
lemma w0_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < w0 ρ := by unfold w0; positivity
lemma w0_le_wt {ρ : ℝ} (hρ : 0 ≤ ρ) {y : EuclideanSpace ℝ (Fin d)} (hy : ρ ≤ ‖y‖) :
    w0 ρ ≤ wt y := by
  unfold w0 wt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ρ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hρ hy 2
  nlinarith
lemma frac_le_half (r : ℝ) : r / (1 + r ^ 2) ≤ 1 / 2 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (r - 1)]
noncomputable def bigJ (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  if ρ < ‖y‖ then f (x + y) - f x else 0
lemma abs_bigJ_le {ρ : ℝ} (hρ : 0 < ρ) {f : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (x y : EuclideanSpace ℝ (Fin d)) :
    |bigJ ρ f x y| ≤ (2 * B / w0 ρ) * wt y := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hw := w0_pos hρ
  unfold bigJ
  split_ifs with hy
  · have h1 : |f (x + y) - f x| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hB (x + y), hB x])
    have h2 : 1 ≤ wt y / w0 ρ := by rw [le_div_iff₀ hw, one_mul]; exact w0_le_wt hρ.le hy.le
    calc |f (x + y) - f x| ≤ 2 * B * 1 := by linarith
      _ ≤ 2 * B * (wt y / w0 ρ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * B / w0 ρ) * wt y := by ring
  · rw [abs_zero]; exact mul_nonneg (div_nonneg (by positivity) hw.le) (wt_nonneg y)
lemma measurable_bigJ {ρ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable (bigJ ρ f x) := by
  unfold bigJ
  refine Measurable.ite (measurableSet_lt measurable_const measurable_norm) ?_ measurable_const
  exact (hf.comp (by fun_prop)).measurable.sub measurable_const
end LevyKS
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyKS
open EthierKurtz
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
structure Pot (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (h u H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ) : Prop where
  good : GoodU u B
  pde : ∀ z, dtu u z + Lop a₀ 0 (D1u u z) (D2u u z) - lam * u z = - h z
  Hmeas : Measurable H
  Hnn : ∀ z, 0 ≤ H z
  Hle : ∀ z, H z ≤ B
  Hd2 : ∀ z (i j : Fin d),
    |D2u u z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ H z
  Htay : ∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ 1 →
    |u (t, x + y) - u (t, x) - D1u u (t, x) y| ≤ ‖y‖ ^ 2 * H (t, x)
noncomputable def Kf
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  GenU a b ν (shiftf u y) z.1 (z.1.toNNReal, z.2) -
    Lop a₀ 0 (D1u u (z.1, z.2 + y)) (D2u u (z.1, z.2 + y))
noncomputable def Kb
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y', bigJ ρ (fun x => u (z.1, x + y)) z.2 y' ∂(ν (z.1.toNNReal, z.2))
section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
lemma Kf_eq (hu : GoodU u B) (y : EuclideanSpace ℝ (Fin d)) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Kf a b ν a₀ u y z = Lop (a (z.1.toNNReal, z.2) - a₀) (b (z.1.toNNReal, z.2))
        (D1u u (z.1, z.2 + y)) (D2u u (z.1, z.2 + y)) +
      jumpOp (ν (z.1.toNNReal, z.2)) (fun x => u (z.1, x + y)) z.2 := by
  unfold Kf
  rw [GenU_eq (hu.shift y), GoodU.D1u_shift, GoodU.D2u_shift]
  have e : Lop (a (z.1.toNNReal, z.2) - a₀) (b (z.1.toNNReal, z.2)) (D1u u (z.1, z.2 + y))
      (D2u u (z.1, z.2 + y)) = Lop (a (z.1.toNNReal, z.2)) (b (z.1.toNNReal, z.2))
        (D1u u (z.1, z.2 + y)) (D2u u (z.1, z.2 + y)) -
      Lop a₀ 0 (D1u u (z.1, z.2 + y)) (D2u u (z.1, z.2 + y)) := by
    rw [Lop_sub, sub_zero]
  rw [e]
  simp only
  have e2 : (fun x => shiftf u y (z.1, x)) = fun x => u (z.1, x + y) := rfl
  rw [e2]
  ring
lemma measurable_Kf (hc : CoefHyp a b ν M) (hu : GoodU u B) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable (Kf a b ν a₀ u y) := by
  unfold Kf
  refine (measurable_GenU' hc (hu.shift y) measurable_fst
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).sub ?_
  have hs : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1, z.2 + y)) := by fun_prop
  exact measurable_Lop measurable_const measurable_const
    (hu.continuous_D1u.comp hs).measurable (hu.continuous_D2u.comp hs).measurable
lemma abs_Kf_le (hc : CoefHyp a b ν M) (hu : GoodU u B) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    |Kf a b ν a₀ u y z| ≤ Kg d M B + ((d : ℝ) ^ 2 / 2) * ‖a₀‖ * B := by
  unfold Kf
  refine (abs_sub _ _).trans (add_le_add (abs_GenU_le hc (hu.shift y) _ _) ?_)
  refine (abs_Lop_le _ _ _ _).trans ?_
  simp only [norm_zero, mul_zero, add_zero]
  have := (hu.slice_bd z.1 (z.2 + y)).2.2
  exact mul_le_mul_of_nonneg_left this (by positivity)
lemma BM_Kf (hc : CoefHyp a b ν M) (hu : GoodU u B) (y : EuclideanSpace ℝ (Fin d)) :
    BM (Kf a b ν a₀ u y) (Kg d M B + ((d : ℝ) ^ 2 / 2) * ‖a₀‖ * B) :=
  ⟨measurable_Kf hc hu y, abs_Kf_le hc hu y⟩
lemma measurable_Kb (hc : CoefHyp a b ν M) (hu : GoodU u B) {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin d)) : Measurable (Kb ν ρ u y) := by
  unfold Kb
  refine measurable_jump hc.hν ((measurable_real_toNNReal.comp measurable_fst).prodMk
    measurable_snd) (G := fun z y' => bigJ ρ (fun x => u (z.1, x + y)) z.2 y') ?_
    (fun z y' => abs_bigJ_le hρ (fun x => hu.abs_le _) z.2 y')
  show Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
    if ρ < ‖p.2‖ then u (p.1.1, p.1.2 + p.2 + y) - u (p.1.1, p.1.2 + y) else 0)
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd.norm) ?_ measurable_const
  exact ((hu.smooth.continuous.comp (by fun_prop)).sub
    (hu.smooth.continuous.comp (by fun_prop))).measurable
lemma abs_Kb_le (hc : CoefHyp a b ν M) {B₀ : ℝ} (hB₀ : ∀ z, |u z| ≤ B₀) {ρ Mw : ℝ} (hρ : 0 < ρ)
    (hMw : ∀ q, ∫ y, wt y ∂(ν q) ≤ Mw) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : |Kb ν ρ u y z| ≤ (2 * B₀ / w0 ρ) * Mw := by
  have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀ 0)
  unfold Kb
  refine (abs_integral_jump_le (hc.hν.fin _) (abs_bigJ_le hρ (fun x => hB₀ _) z.2)).trans ?_
  exact mul_le_mul_of_nonneg_left (hMw _) (div_nonneg (by positivity) (w0_pos hρ).le)
end
end LevyKS
end
section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace LevyEK
open LevyKS
noncomputable def Sprof (y : ℝ) : ℝ := Real.smoothTransition (1 - y)
lemma Sprof_contDiff : ContDiff ℝ ∞ Sprof :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id)
lemma Sprof_eq_one {y : ℝ} (hy : y ≤ 0) : Sprof y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma Sprof_eq_zero {y : ℝ} (hy : 1 ≤ y) : Sprof y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma Sprof_nonneg (y : ℝ) : 0 ≤ Sprof y := Real.smoothTransition.nonneg _
lemma Sprof_le_one (y : ℝ) : Sprof y ≤ 1 := Real.smoothTransition.le_one _
lemma bound_of_locconst {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (hloc : ∀ y, y ∉ Set.Icc a b → ∃ c, f =ᶠ[𝓝 y] fun _ => c) (i : ℕ) (hi : i ≠ 0) :
    ∃ C, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    ((hf.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn)
  refine ⟨max C 0, fun y => ?_⟩
  by_cases hy : y ∈ Set.Icc a b
  · exact (hC y hy).trans (le_max_left _ _)
  · obtain ⟨c, hc⟩ := hloc y hy
    have := (hc.iteratedFDeriv ℝ i).eq_of_nhds
    rw [this, iteratedFDeriv_const_of_ne hi]
    simp
lemma Sprof_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ i, i ≤ 2 → ∀ y, ‖iteratedFDeriv ℝ i Sprof y‖ ≤ C := by
  have hloc : ∀ y, y ∉ Set.Icc (0 : ℝ) 1 → ∃ c, Sprof =ᶠ[𝓝 y] fun _ => c := by
    intro y hy
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with hy | hy
    · exact ⟨1, (eventually_lt_nhds hy).mono fun z hz => Sprof_eq_one hz.le⟩
    · exact ⟨0, (eventually_gt_nhds hy).mono fun z hz => Sprof_eq_zero hz.le⟩
  obtain ⟨C1, hC1⟩ := bound_of_locconst Sprof_contDiff hloc 1 one_ne_zero
  obtain ⟨C2, hC2⟩ := bound_of_locconst Sprof_contDiff hloc 2 two_ne_zero
  refine ⟨max 1 (max C1 C2), le_max_left _ _, fun i hi y => ?_⟩
  interval_cases i
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (Sprof_nonneg y)]
    exact (Sprof_le_one y).trans (le_max_left _ _)
  · exact (hC1 y).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC2 y).trans ((le_max_right _ _).trans (le_max_right _ _))
variable {d : ℕ}
noncomputable def quadG (x₀ : EuclideanSpace ℝ (Fin d)) (R w : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖x - x₀‖ ^ 2 - R ^ 2) * w⁻¹
lemma hasFDerivAt_quadG (x₀ : EuclideanSpace ℝ (Fin d)) (R w : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quadG x₀ R w) ((2 * w⁻¹) • innerSL ℝ (x - x₀)) x := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => ‖x - x₀‖ ^ 2)
      (2 • (innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ _)) x :=
    ((hasFDerivAt_id x).sub_const x₀).norm_sq
  have h2 := (h1.sub_const (R ^ 2)).mul_const w⁻¹
  unfold quadG
  refine h2.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast; ring
lemma fderiv_quadG (x₀ : EuclideanSpace ℝ (Fin d)) (R w : ℝ) :
    fderiv ℝ (quadG x₀ R w) = fun x => (2 * w⁻¹) • innerSL ℝ (x - x₀) :=
  funext fun x => (hasFDerivAt_quadG x₀ R w x).fderiv
lemma contDiff_quadG (x₀ : EuclideanSpace ℝ (Fin d)) (R w : ℝ) : ContDiff ℝ ∞ (quadG x₀ R w) := by
  unfold quadG
  exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).mul contDiff_const
lemma norm_fderiv_quadG (x₀ : EuclideanSpace ℝ (Fin d)) {R w : ℝ} (hw : 0 < w)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (quadG x₀ R w) x‖ ≤ 2 * w⁻¹ * ‖x - x₀‖ := by
  rw [fderiv_quadG, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
lemma norm_fderiv2_quadG (x₀ : EuclideanSpace ℝ (Fin d)) {R w : ℝ} (hw : 0 < w)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ (quadG x₀ R w)) x‖ ≤ 2 * w⁻¹ := by
  rw [fderiv_quadG]
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => (2 * w⁻¹) • innerSL ℝ (x - x₀))
      ((2 * w⁻¹) • ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] _).comp
        (ContinuousLinearMap.id ℝ _))) x :=
    (((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const x₀))).const_smul (2 * w⁻¹)
  rw [h.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp [innerSL_apply_norm]
noncomputable def cutS (x₀ : EuclideanSpace ℝ (Fin d)) (R w : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Sprof (quadG x₀ R w x)
lemma contDiff_cutS (x₀ : EuclideanSpace ℝ (Fin d)) (R w : ℝ) : ContDiff ℝ ∞ (cutS x₀ R w) :=
  Sprof_contDiff.comp (contDiff_quadG x₀ R w)
lemma cutS_nonneg (x₀ : EuclideanSpace ℝ (Fin d)) (R w : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cutS x₀ R w x := Sprof_nonneg _
lemma cutS_le_one (x₀ : EuclideanSpace ℝ (Fin d)) (R w : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cutS x₀ R w x ≤ 1 := Sprof_le_one _
lemma cutS_eq_one (x₀ : EuclideanSpace ℝ (Fin d)) {R w : ℝ} (hw : 0 < w) (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x - x₀‖ ≤ R) : cutS x₀ R w x = 1 := by
  apply Sprof_eq_one
  unfold quadG
  have : ‖x - x₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.2 hw.le)
lemma cutS_eq_zero (x₀ : EuclideanSpace ℝ (Fin d)) {R w : ℝ} (hw : 0 < w)
    {x : EuclideanSpace ℝ (Fin d)} (hx : R ^ 2 + w ≤ ‖x - x₀‖ ^ 2) : cutS x₀ R w x = 0 := by
  apply Sprof_eq_zero
  unfold quadG
  rw [le_mul_inv_iff₀ hw]; linarith
lemma norm_lt_of_cutS_ne (x₀ : EuclideanSpace ℝ (Fin d)) {R w : ℝ} (hw : 0 < w)
    {x : EuclideanSpace ℝ (Fin d)} (hx : cutS x₀ R w x ≠ 0) : ‖x - x₀‖ ^ 2 < R ^ 2 + w := by
  by_contra h
  exact hx (cutS_eq_zero x₀ hw (not_lt.1 h))
lemma iteratedFDeriv_eq_zero_of_ball {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {ρ : ℝ} (hρ : 0 < ρ) (h0 : ∀ y, ‖y - x‖ < ρ → f y = 0) (i : ℕ) :
    iteratedFDeriv ℝ i f x = 0 := by
  have hev : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds x hρ] with y hy
    exact h0 y (by rwa [Metric.mem_ball, dist_eq_norm] at hy)
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi; ext v; simp
  · rw [iteratedFDeriv_const_of_ne hi.ne']; rfl
lemma cutS_deriv_bound (x₀ : EuclideanSpace ℝ (Fin d)) {R w Q : ℝ} (hw : 0 < w) (hQ : 0 ≤ Q)
    {C : ℝ} (hC : ∀ i, i ≤ 2 → ∀ y, ‖iteratedFDeriv ℝ i Sprof y‖ ≤ C)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x - x₀‖ ≤ Q) (n : ℕ) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (cutS x₀ R w) x‖ ≤ n.factorial * C * (2 * w⁻¹ * (Q + 1) + 1) ^ n := by
  set D := 2 * w⁻¹ * (Q + 1) + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; have : 0 ≤ 2 * w⁻¹ * (Q + 1) := by positivity
                         linarith
  refine norm_iteratedFDeriv_comp_le Sprof_contDiff (contDiff_quadG x₀ R w)
    (by exact_mod_cast le_top) x (fun i hi => hC i (hi.trans hn) _) ?_
  intro i hi1 hi2
  have hi3 : i ≤ 2 := hi2.trans hn
  interval_cases i
  · rw [norm_iteratedFDeriv_one, pow_one]
    refine (norm_fderiv_quadG x₀ hw x).trans ?_
    rw [hD]
    have : 2 * w⁻¹ * ‖x - x₀‖ ≤ 2 * w⁻¹ * (Q + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · rw [← norm_fderiv_fderiv_eq]
    refine (norm_fderiv2_quadG x₀ hw x).trans ?_
    have h1 : 2 * w⁻¹ ≤ D := by
      rw [hD]
      have : 2 * w⁻¹ * 1 ≤ 2 * w⁻¹ * (Q + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    nlinarith
end LevyEK
end
section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace LevyEK
open LevyKS
variable {d : ℕ}
structure NestCut (φ φ' : EuclideanSpace ℝ (Fin d) → ℝ) (ρ c₁ c₂ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ x, 0 ≤ φ x
  le_one : ∀ x, φ x ≤ 1
  nonneg' : ∀ x, 0 ≤ φ' x
  le_one' : ∀ x, φ' x ≤ 1
  ρpos : 0 < ρ
  c₁nn : 0 ≤ c₁
  c₂nn : 0 ≤ c₂
  near : ∀ x y, ‖y‖ ≤ ρ → φ (x + y) ≠ 0 → φ' x = 1
  van : ∀ x, φ' x ≠ 1 → φ x = 0 ∧ fderiv ℝ φ x = 0 ∧ fderiv ℝ (fderiv ℝ φ) x = 0
  d1 : ∀ x, ‖fderiv ℝ φ x‖ ≤ c₁
  d2 : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ c₂
  cont' : Continuous φ'
section family
variable (x₀ : EuclideanSpace ℝ (Fin d)) (r s : ℝ)
noncomputable def Rn (k : ℕ) : ℝ := r + s * (1 - (1 / 2 : ℝ) ^ k)
noncomputable def rh (k : ℕ) : ℝ := s * (1 / 2 : ℝ) ^ k / 4
noncomputable def wn (k : ℕ) : ℝ := 2 * r * rh s k
noncomputable def phi (k : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := cutS x₀ (Rn r s k) (wn r s k)
noncomputable def Dn (k : ℕ) : ℝ := 2 * (wn r s k)⁻¹ * (r + 2 * s + 1) + 1
variable {r s}
lemma rh_pos (hs : 0 < s) (k : ℕ) : 0 < rh s k := by unfold rh; positivity
lemma wn_pos (hr : 0 < r) (hs : 0 < s) (k : ℕ) : 0 < wn r s k := by
  unfold wn; have := rh_pos hs k; positivity
lemma Rn_ge (hs : 0 < s) (k : ℕ) : r ≤ Rn r s k := by
  unfold Rn
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith
lemma Rn_le (hs : 0 < s) (k : ℕ) : Rn r s k ≤ r + s := by
  unfold Rn
  have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  nlinarith
lemma Rn_succ (k : ℕ) : Rn r s (k + 1) = Rn r s k + 2 * rh s k := by
  unfold Rn rh; rw [pow_succ]; ring
lemma rh_le (hs : 0 < s) (k : ℕ) : rh s k ≤ s / 4 := by
  unfold rh
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : s * (1 / 2 : ℝ) ^ k ≤ s := by nlinarith
  linarith
lemma phi_ne_norm (hr : 0 < r) (hs : 0 < s) {k : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : phi x₀ r s k x ≠ 0) : ‖x - x₀‖ < Rn r s k + rh s k := by
  have h := norm_lt_of_cutS_ne x₀ (wn_pos hr hs k) hx
  have hR := Rn_ge (r := r) hs k
  have hρ := rh_pos hs k
  have hlt : ‖x - x₀‖ ^ 2 < (Rn r s k + rh s k) ^ 2 := by
    calc ‖x - x₀‖ ^ 2 < Rn r s k ^ 2 + wn r s k := h
      _ ≤ (Rn r s k + rh s k) ^ 2 := by unfold wn; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hlt
lemma phi_near (hr : 0 < r) (hs : 0 < s) (k : ℕ) (x y : EuclideanSpace ℝ (Fin d))
    (hy : ‖y‖ ≤ rh s k) (hne : phi x₀ r s k (x + y) ≠ 0) : phi x₀ r s (k + 1) x = 1 := by
  have h := phi_ne_norm x₀ hr hs hne
  apply cutS_eq_one x₀ (wn_pos hr hs _) (by linarith [Rn_ge (r := r) hs (k + 1)])
  rw [Rn_succ]
  have : ‖x - x₀‖ ≤ ‖x + y - x₀‖ + ‖y‖ := by
    calc ‖x - x₀‖ = ‖(x + y - x₀) - y‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  linarith
lemma phi_zero_far (hr : 0 < r) (hs : 0 < s) (k : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : r + 2 * s ≤ ‖x - x₀‖) : phi x₀ r s k x = 0 := by
  by_contra h
  have h1 := phi_ne_norm x₀ hr hs h
  have := Rn_le (r := r) hs k
  have := rh_le hs k
  linarith
lemma phi_iter_bound (hr : 0 < r) (hs : 0 < s) {C : ℝ}
    (hC : ∀ i, i ≤ 2 → ∀ y, ‖iteratedFDeriv ℝ i Sprof y‖ ≤ C) (k : ℕ) (n : ℕ) (hn : n ≤ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n (phi x₀ r s k) x‖ ≤ n.factorial * C * Dn r s k ^ n := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num) 0)
  by_cases hx : ‖x - x₀‖ ≤ r + 2 * s
  · exact cutS_deriv_bound x₀ (wn_pos hr hs k) (by positivity) hC hx n hn
  · push Not at hx
    have hz := iteratedFDeriv_eq_zero_of_ball (f := phi x₀ r s k) (x := x)
      (ρ := ‖x - x₀‖ - (r + 2 * s)) (by linarith) (fun y hy => by
        apply phi_zero_far x₀ hr hs
        have : ‖x - x₀‖ ≤ ‖y - x₀‖ + ‖y - x‖ := by
          calc ‖x - x₀‖ = ‖(y - x₀) - (y - x)‖ := by congr 1; abel
            _ ≤ _ := norm_sub_le _ _
        linarith) n
    rw [hz, norm_zero]
    unfold Dn
    have := wn_pos hr hs k
    positivity
lemma phi_van (hr : 0 < r) (hs : 0 < s) (k : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (hx : phi x₀ r s (k + 1) x ≠ 1) :
    phi x₀ r s k x = 0 ∧ fderiv ℝ (phi x₀ r s k) x = 0 ∧
      fderiv ℝ (fderiv ℝ (phi x₀ r s k)) x = 0 := by
  have h0 : ∀ y, ‖y - x‖ < rh s k → phi x₀ r s k y = 0 := by
    intro y hy
    by_contra hne
    apply hx
    refine phi_near x₀ hr hs k x (y - x) hy.le ?_
    rwa [add_sub_cancel]
  have hρ := rh_pos hs k
  refine ⟨by simpa using h0 x (by simpa using hρ), ?_, ?_⟩
  · have := iteratedFDeriv_eq_zero_of_ball hρ h0 1
    have h1 : ‖fderiv ℝ (phi x₀ r s k) x‖ = 0 := by
      rw [← norm_iteratedFDeriv_one, this, norm_zero]
    exact norm_eq_zero.mp h1
  · have := iteratedFDeriv_eq_zero_of_ball hρ h0 2
    have h2 : ‖fderiv ℝ (fderiv ℝ (phi x₀ r s k)) x‖ = 0 := by
      rw [norm_fderiv_fderiv_eq, this, norm_zero]
    exact ContinuousLinearMap.ext fun v => by
      have := (fderiv ℝ (fderiv ℝ (phi x₀ r s k)) x).le_opNorm v
      rw [h2, zero_mul] at this
      exact norm_le_zero_iff.mp this
lemma nestCut_phi (hr : 0 < r) (hs : 0 < s) {C : ℝ}
    (hC : ∀ i, i ≤ 2 → ∀ y, ‖iteratedFDeriv ℝ i Sprof y‖ ≤ C) (k : ℕ) :
    NestCut (phi x₀ r s k) (phi x₀ r s (k + 1)) (rh s k) (C * Dn r s k)
      (2 * C * Dn r s k ^ 2) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num) 0)
  have hD : 0 ≤ Dn r s k := by unfold Dn; have := wn_pos hr hs k; positivity
  refine ⟨contDiff_cutS _ _ _, fun x => cutS_nonneg _ _ _ _, fun x => cutS_le_one _ _ _ _,
    fun x => cutS_nonneg _ _ _ _, fun x => cutS_le_one _ _ _ _, rh_pos hs k, by positivity,
    by positivity, phi_near x₀ hr hs k, phi_van x₀ hr hs k, fun x => ?_, fun x => ?_,
    (contDiff_cutS _ _ _).continuous⟩
  · rw [← norm_iteratedFDeriv_one]
    have := phi_iter_bound x₀ hr hs hC k 1 (by norm_num) x
    simpa using this
  · rw [norm_fderiv_fderiv_eq]
    have := phi_iter_bound x₀ hr hs hC k 2 (by norm_num) x
    simpa using this
lemma phi_zero_eq_one (hr : 0 < r) (hs : 0 < s) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x - x₀‖ ≤ r) : phi x₀ r s 0 x = 1 :=
  cutS_eq_one x₀ (wn_pos hr hs 0) (by linarith [Rn_ge (r := r) hs 0])
    (by unfold Rn; simpa using hx)
lemma hasCompactSupport_phi (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    HasCompactSupport (phi x₀ r s k) := by
  apply HasCompactSupport.intro (isCompact_closedBall x₀ (r + 2 * s))
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
  exact phi_zero_far x₀ hr hs k hx.le
lemma Dn_le (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    Dn r s k ≤ (4 * (r + 2 * s + 1) / (r * s) + 1) * 2 ^ k := by
  unfold Dn wn rh
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have e : (2 * r * (s * (1 / 2 : ℝ) ^ k / 4))⁻¹ = 2 * 2 ^ k / (r * s) := by
    rw [one_div, inv_pow]; field_simp; ring
  rw [e]
  have : 2 * (2 * 2 ^ k / (r * s)) * (r + 2 * s + 1) = 4 * (r + 2 * s + 1) / (r * s) * 2 ^ k := by
    field_simp; ring
  rw [this]; nlinarith
lemma rh_inv_sq_le (hs : 0 < s) (k : ℕ) : (rh s k)⁻¹ ^ 2 ≤ 16 / s ^ 2 * 4 ^ k := by
  have e : rh s k = s / (4 * 2 ^ k) := by
    unfold rh; rw [one_div, inv_pow]; field_simp
  rw [e, inv_div, div_pow, mul_pow,
    show ((2 : ℝ) ^ k) ^ 2 = 4 ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  apply le_of_eq; ring
end family
end LevyEK
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyEK
open LevyKS EthierKurtz
variable {d : ℕ}
section prod
variable {f g : EuclideanSpace ℝ (Fin d) → ℝ}
lemma fderiv_mul_eq (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    fderiv ℝ (fun x => f x * g x) = fun x => f x • fderiv ℝ g x + g x • fderiv ℝ f x := by
  funext x
  exact fderiv_fun_mul (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)
lemma fderiv2_mul_apply (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x v v' : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun x => f x * g x)) x v v' =
      f x * fderiv ℝ (fderiv ℝ g) x v v' + fderiv ℝ f x v * fderiv ℝ g x v' +
      g x * fderiv ℝ (fderiv ℝ f) x v v' + fderiv ℝ g x v * fderiv ℝ f x v' := by
  rw [fderiv_mul_eq hf hg]
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hdg' : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : HasFDerivAt (fun x => f x • fderiv ℝ g x + g x • fderiv ℝ f x)
      (f x • fderiv ℝ (fderiv ℝ g) x + (fderiv ℝ f x).smulRight (fderiv ℝ g x) +
        (g x • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ g x).smulRight (fderiv ℝ f x))) x :=
    (((hdf x).hasFDerivAt.smul (hdg' x).hasFDerivAt).add
      ((hdg x).hasFDerivAt.smul (hdf' x).hasFDerivAt))
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring
lemma taylor_mul_eq (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y : EuclideanSpace ℝ (Fin d)) :
    f (x + y) * g (x + y) - f x * g x - fderiv ℝ (fun x => f x * g x) x y =
      f (x + y) * (g (x + y) - g x - fderiv ℝ g x y) + g x * (f (x + y) - f x - fderiv ℝ f x y) +
        (f (x + y) - f x) * fderiv ℝ g x y := by
  rw [fderiv_mul_eq hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring
lemma abs_D2_apply_le (D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (i j : Fin d) : |D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖D‖ := by
  rw [← Real.norm_eq_abs]
  refine ((D (EuclideanSpace.single i 1)).le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _)).trans ?_
  simp
lemma abs_D1_apply_le (D : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (i : Fin d) :
    |D (EuclideanSpace.single i 1)| ≤ ‖D‖ := by
  rw [← Real.norm_eq_abs]
  refine (D.le_opNorm _).trans ?_
  simp
lemma abs_sub_le_of_fderiv (hf : ContDiff ℝ 2 f) {c : ℝ} (hc : ∀ x, ‖fderiv ℝ f x‖ ≤ c)
    (x y : EuclideanSpace ℝ (Fin d)) : |f (x + y) - f x| ≤ c * ‖y‖ := by
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (f := f)
    (fun z _ => hf.differentiable (by norm_num) z) (fun z _ => hc z) convex_univ
    (Set.mem_univ x) (Set.mem_univ (x + y))
  rwa [Real.norm_eq_abs, add_sub_cancel_left] at this
end prod
lemma grad_le_of_taylor {f : EuclideanSpace ℝ (Fin d) → ℝ} {B₀ H₀ η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hB : ∀ x, |f x| ≤ B₀) (x : EuclideanSpace ℝ (Fin d))
    (htay : ∀ y, ‖y‖ ≤ 1 → |f (x + y) - f x - fderiv ℝ f x y| ≤ ‖y‖ ^ 2 * H₀) (hH : 0 ≤ H₀) :
    ‖fderiv ℝ f x‖ ≤ 2 * B₀ / η + η * H₀ := by
  have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (hB x)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set y := (η / ‖v‖) • v with hy
  have hyn : ‖y‖ = η := by
    rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  have h1 := htay y (by rw [hyn]; exact hη1)
  have h2 : |fderiv ℝ f x y| ≤ 2 * B₀ + η ^ 2 * H₀ := by
    have e : fderiv ℝ f x y = (f (x + y) - f x) - (f (x + y) - f x - fderiv ℝ f x y) := by ring
    rw [e, hyn] at *
    refine (abs_sub _ _).trans ?_
    have := abs_sub (f (x + y)) (f x)
    linarith [hB (x + y), hB x]
  have e2 : fderiv ℝ f x y = (η / ‖v‖) * fderiv ℝ f x v := by
    rw [hy, map_smul, smul_eq_mul]
  rw [e2, abs_mul, abs_of_pos (by positivity)] at h2
  rw [Real.norm_eq_abs]
  have h3 : |fderiv ℝ f x v| ≤ (2 * B₀ + η ^ 2 * H₀) * ‖v‖ / η := by
    rw [le_div_iff₀ hη]
    have := mul_le_mul_of_nonneg_left h2 hvn.le
    rw [← mul_assoc, mul_div_cancel₀ _ hvn.ne'] at this
    linarith
  calc |fderiv ℝ f x v| ≤ (2 * B₀ + η ^ 2 * H₀) * ‖v‖ / η := h3
    _ = (2 * B₀ / η + η * H₀) * ‖v‖ := by field_simp
lemma jump_split' {m : Measure (EuclideanSpace ℝ (Fin d))}
    (hm : Integrable (wt : EuclideanSpace ℝ (Fin d) → ℝ) m)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    {ρ ε Mw H₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hε : ∫ y in Metric.closedBall 0 ρ, wt y ∂m ≤ ε) (hMw : ∫ y, wt y ∂m ≤ Mw) (hH₀ : 0 ≤ H₀)
    (x : EuclideanSpace ℝ (Fin d))
    (htay : ∀ y, ‖y‖ ≤ ρ → |f (x + y) - f x - fderiv ℝ f x y| ≤ ‖y‖ ^ 2 * H₀) :
    |jumpOp m f x - ∫ y, bigJ ρ f x y ∂m| ≤
      (2 * H₀ + ‖fderiv ℝ f x‖) * ε + ‖fderiv ℝ f x‖ * Mw / (2 * w0 ρ) := by
  have hw := w0_pos hρ0
  set D := fderiv ℝ f x with hD
  have hDn : 0 ≤ ‖D‖ := norm_nonneg _
  have hJm : Measurable (fun y => f (x + y) - f x - D y / (1 + ‖y‖ ^ 2)) := by
    refine Continuous.measurable ?_
    refine ((hf.continuous.comp (by fun_prop)).sub continuous_const).sub ?_
    exact (D.continuous).div (by fun_prop) (fun y => by positivity)
  have int1 : Integrable (fun y => f (x + y) - f x - D y / (1 + ‖y‖ ^ 2)) m :=
    integrable_jump hm hJm.aestronglyMeasurable (jump_integrand_le hf hB x)
  have int2 : Integrable (fun y => bigJ ρ f x y) m :=
    integrable_jump hm (measurable_bigJ hf.continuous x).aestronglyMeasurable
      (abs_bigJ_le hρ0 (fun z => (hB z).1) x)
  set Q : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
    (2 * H₀ + ‖D‖) * (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ).indicator wt y +
      (‖D‖ / (2 * w0 ρ)) * wt y with hQ
  have hpt : ∀ y, |(f (x + y) - f x - D y / (1 + ‖y‖ ^ 2)) - bigJ ρ f x y| ≤ Q y := by
    intro y
    have hDy : |D y| ≤ ‖D‖ * ‖y‖ := by rw [← Real.norm_eq_abs]; exact D.le_opNorm y
    by_cases hy : ρ < ‖y‖
    · have hnot : y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      simp only [hQ, bigJ, if_pos hy, Set.indicator_of_notMem hnot, mul_zero, zero_add]
      have e : f (x + y) - f x - D y / (1 + ‖y‖ ^ 2) - (f (x + y) - f x) =
          -(D y / (1 + ‖y‖ ^ 2)) := by ring
      rw [e, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 1 + ‖y‖ ^ 2)]
      have h1 : |D y| / (1 + ‖y‖ ^ 2) ≤ ‖D‖ * (‖y‖ / (1 + ‖y‖ ^ 2)) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hDy (by positivity)
      have h2 : ‖D‖ * (‖y‖ / (1 + ‖y‖ ^ 2)) ≤ ‖D‖ * (1 / 2) :=
        mul_le_mul_of_nonneg_left (frac_le_half _) hDn
      have h3 : 1 ≤ wt y / w0 ρ := by
        rw [le_div_iff₀ hw, one_mul]; exact w0_le_wt hρ0.le hy.le
      have h4 : ‖D‖ * (1 / 2) ≤ ‖D‖ / (2 * w0 ρ) * wt y := by
        have : ‖D‖ / (2 * w0 ρ) * wt y = ‖D‖ * (1 / 2) * (wt y / w0 ρ) := by
          field_simp
        rw [this]
        exact le_mul_of_one_le_right (by positivity) h3
      linarith
    · have hin : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hyρ : ‖y‖ ≤ ρ := not_lt.1 hy
      have hy1 : ‖y‖ ≤ 1 := hyρ.trans hρ1
      simp only [hQ, bigJ, if_neg hy, Set.indicator_of_mem hin, sub_zero]
      have e : f (x + y) - f x - D y / (1 + ‖y‖ ^ 2) =
          (f (x + y) - f x - D y) + D y * wt y := by
        unfold wt; field_simp; ring
      rw [e]
      have t1 : |f (x + y) - f x - D y| ≤ 2 * H₀ * wt y := by
        refine (htay y hyρ).trans ?_
        have := sq_le_two_wt hy1
        nlinarith
      have t2 : |D y * wt y| ≤ ‖D‖ * wt y := by
        rw [abs_mul, abs_of_nonneg (wt_nonneg y)]
        refine mul_le_mul_of_nonneg_right (hDy.trans ?_) (wt_nonneg y)
        exact mul_le_of_le_one_right hDn hy1
      have t3 : 0 ≤ ‖D‖ / (2 * w0 ρ) * wt y := by
        have := wt_nonneg y; positivity
      calc |f (x + y) - f x - D y + D y * wt y| ≤ 2 * H₀ * wt y + ‖D‖ * wt y :=
            (abs_add_le _ _).trans (add_le_add t1 t2)
        _ ≤ _ := by nlinarith
  have hQi : Integrable Q m := by
    refine Integrable.add ?_ (hm.const_mul _)
    exact (hm.indicator measurableSet_closedBall).const_mul _
  unfold jumpOp
  rw [← integral_sub int1 int2]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (int1.sub int2).abs hQi hpt).trans ?_
  rw [hQ, integral_add ((hm.indicator measurableSet_closedBall).const_mul _) (hm.const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_closedBall]
  have hc1 : 0 ≤ 2 * H₀ + ‖D‖ := by positivity
  have hc2 : 0 ≤ ‖D‖ / (2 * w0 ρ) := by positivity
  calc (2 * H₀ + ‖D‖) * ∫ y in Metric.closedBall 0 ρ, wt y ∂m + ‖D‖ / (2 * w0 ρ) * ∫ y, wt y ∂m
      ≤ (2 * H₀ + ‖D‖) * ε + ‖D‖ / (2 * w0 ρ) * Mw := by gcongr
    _ = _ := by ring
section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
lemma abs_Kf_sub_Kb_pt (hc : CoefHyp a b ν M) (hu : GoodU u B) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) (y : EuclideanSpace ℝ (Fin d)) (z : ℝ × EuclideanSpace ℝ (Fin d)) {H₀ : ℝ}
    (hH0 : 0 ≤ H₀)
    (hd2 : ∀ i j : Fin d, |D2u u (z.1, z.2 + y) (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ H₀)
    (htay : ∀ y', ‖y'‖ ≤ ρ → |u (z.1, z.2 + y + y') - u (z.1, z.2 + y) -
      D1u u (z.1, z.2 + y) y'| ≤ ‖y'‖ ^ 2 * H₀) :
    |Kf a b ν a₀ u y z - Kb ν ρ u y z| ≤
      (((d : ℝ) ^ 2 / 2) * ‖a (z.1.toNNReal, z.2) - a₀‖ +
          2 * ∫ y' in Metric.closedBall 0 ρ, wt y' ∂(ν (z.1.toNNReal, z.2))) * H₀ +
        (‖b (z.1.toNNReal, z.2)‖ + ∫ y' in Metric.closedBall 0 ρ, wt y' ∂(ν (z.1.toNNReal, z.2)) +
          (∫ y', wt y' ∂(ν (z.1.toNNReal, z.2))) / (2 * w0 ρ)) * ‖D1u u (z.1, z.2 + y)‖ := by
  set q : ℝ≥0 × EuclideanSpace ℝ (Fin d) := (z.1.toNNReal, z.2) with hq
  set D1 := D1u u (z.1, z.2 + y) with hD1
  set εj := ∫ y' in Metric.closedBall 0 ρ, wt y' ∂(ν q) with hεj
  set Mq := ∫ y', wt y' ∂(ν q) with hMq
  have hL : |Lop (a q - a₀) (b q) D1 (D2u u (z.1, z.2 + y))| ≤
      ((d : ℝ) ^ 2 / 2) * ‖a q - a₀‖ * H₀ + ‖D1‖ * ‖b q‖ :=
    abs_Lop_le' _ _ _ _ hd2
  have hf2 : ContDiff ℝ 2 (fun x => u (z.1, x + y)) :=
    ((hu.shift y).slice_smooth z.1).of_le (by exact_mod_cast ENat.LEInfty.out)
  have hfd : fderiv ℝ (fun x => u (z.1, x + y)) z.2 = D1 :=
    fderiv_comp_add_right (f := fun x => u (z.1, x)) y
  have hJ := jump_split' (hc.hν.fin q) hf2 ((hu.shift y).slice_bd z.1) hρ0 hρ1 le_rfl le_rfl
    hH0 z.2 (fun y' hy' => by
      rw [hfd]
      have := htay y' hy'
      rwa [show z.2 + y + y' = z.2 + y' + y by abel] at this)
  rw [hfd] at hJ
  have e : Kf a b ν a₀ u y z - Kb ν ρ u y z = Lop (a q - a₀) (b q) D1 (D2u u (z.1, z.2 + y)) +
      (jumpOp (ν q) (fun x => u (z.1, x + y)) z.2 -
        ∫ y', bigJ ρ (fun x => u (z.1, x + y)) z.2 y' ∂(ν q)) := by
    rw [Kf_eq hu]; unfold Kb; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ (((d : ℝ) ^ 2 / 2) * ‖a q - a₀‖ * H₀ + ‖D1‖ * ‖b q‖) +
        ((2 * H₀ + ‖D1‖) * εj + ‖D1‖ * Mq / (2 * w0 ρ)) := add_le_add hL hJ
    _ = _ := by ring
theorem lam_shift_identity' {Ω : Type} [MeasurableSpace Ω] (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {lam : ℝ} (hlam : 0 < lam) {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : GoodU u B)
    (hpde : ∀ z, dtu u z + Lop a₀ 0 (D1u u z) (D2u u z) - lam * u z = - h z)
    {Bh : ℝ} (hh : BM h Bh) (y : EuclideanSpace ℝ (Fin d)) :
    Lam lam P X (shiftf h y) = ∫ w, u (0, X 0 w + y) ∂P + Lam lam P X (Kf a b ν a₀ u y) := by
  have hXm := hX.1
  have hR := resolvent_identity' hc hX (hu.shift y) hlam
  have hKBM := BM_Kf (a₀ := a₀) hc hu y
  have hpt : ∀ r w, Real.exp (-(lam * r)) * (dtu (shiftf u y) (r, X r.toNNReal w) -
      lam * shiftf u y (r, X r.toNNReal w) +
        GenU a b ν (shiftf u y) r (r.toNNReal, X r.toNNReal w)) = Real.exp (-(lam * r)) *
      (Kf a b ν a₀ u y (r, X r.toNNReal w) - shiftf h y (r, X r.toNNReal w)) := by
    intro r w
    rw [GoodU.dtu_shift]
    have hp := hpde (r, X r.toNNReal w + y)
    unfold Kf
    simp only [shiftf] at hp ⊢
    congr 1
    linarith
  simp only [hpt] at hR
  have hL := Lam_sub (P := P) hlam hXm hKBM (hh.shift y)
  unfold Lam at hL ⊢
  simp only at hL
  rw [hL] at hR
  simp only [shiftf] at hR ⊢
  linarith
end
end LevyEK
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyEK
open LevyKS EthierKurtz
variable {d : ℕ}
section W
variable (θ : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
def psi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => θ z.1 * φ z.2
def wprod (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
  fun z => psi θ φ z * u z
noncomputable def hsrc (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
  fun z => -(dtu w z + Lop a₀ 0 (D1u w z) (D2u w z) - lam * w z)
end W
lemma exists_bound_iter {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (N : ℕ) :
    ∃ C, ∀ k, k ≤ N → ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C := by
  induction N with
  | zero =>
    obtain ⟨C, hC⟩ := (hf.continuous_iteratedFDeriv (m := 0) (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support (hfc.iteratedFDeriv 0)
    exact ⟨C, fun k hk z => by obtain rfl : k = 0 := by omega
                               exact hC z⟩
  | succ N ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := (hf.continuous_iteratedFDeriv (m := N + 1) (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support (hfc.iteratedFDeriv (N + 1))
    refine ⟨max C C', fun k hk z => ?_⟩
    rcases Nat.lt_or_ge k (N + 1) with h | h
    · exact (hC k (by omega) z).trans (le_max_left _ _)
    · obtain rfl : k = N + 1 := by omega
      exact (hC' z).trans (le_max_right _ _)
section
variable {θ : ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {B : ℝ}
lemma contDiff_psi (hθ : ContDiff ℝ ∞ θ) (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (psi θ φ) :=
  (hθ.comp contDiff_fst).mul (hφ.comp contDiff_snd)
lemma hasCompactSupport_psi (hθc : HasCompactSupport θ) (hφc : HasCompactSupport φ) :
    HasCompactSupport (psi θ φ) := by
  refine HasCompactSupport.intro (hθc.isCompact.prod hφc.isCompact) fun z hz => ?_
  simp only [Set.mem_prod, not_and_or] at hz
  unfold psi
  rcases hz with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
lemma goodU_wprod (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hu : GoodU u B) : ∃ Bw, GoodU (wprod θ φ u) Bw := by
  have hψ := contDiff_psi hθ hφ
  obtain ⟨C, hC⟩ := exists_bound_iter hψ (hasCompactSupport_psi hθc hφc) 3
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num) 0)
  have hB0 := hu.B_nonneg
  refine ⟨8 * (C * B), hψ.mul hu.smooth, fun k hk z => ?_⟩
  have := norm_iteratedFDeriv_mul_le hψ hu.smooth z (n := k)
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  refine this.trans ?_
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (psi θ φ) z‖ *
        ‖iteratedFDeriv ℝ (k - i) u z‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C * B) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hC i (by omega) z)
          (hu.bd (k - i) (by omega) z) (norm_nonneg _) hC0) (Nat.cast_nonneg _)
    _ = 2 ^ k * (C * B) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    _ ≤ 8 * (C * B) := by
        have : (2 : ℝ) ^ k ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
        have h0 : 0 ≤ C * B := by positivity
        nlinarith
lemma fderiv_psi_time (hθ : Differentiable ℝ θ) (hφ : Differentiable ℝ φ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (psi θ φ) z ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) = deriv θ z.1 * φ z.2 := by
  have h1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => θ z.1)
      ((fderiv ℝ θ z.1).comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))) z :=
    (hθ z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => φ z.2)
      ((fderiv ℝ φ z.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) z :=
    (hφ z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h3 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => θ z.1 * φ z.2)
      (θ z.1 • (fderiv ℝ φ z.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) +
        φ z.2 • (fderiv ℝ θ z.1).comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))) z :=
    h1.mul h2
  have e : psi θ φ = fun z : ℝ × EuclideanSpace ℝ (Fin d) => θ z.1 * φ z.2 := rfl
  rw [e, h3.fderiv]
  simp [fderiv_apply_one_eq_deriv]
  ring
lemma dtu_wprod (hθ : ContDiff ℝ ∞ θ) (hφ : ContDiff ℝ ∞ φ) (hu : GoodU u B)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    dtu (wprod θ φ u) z = psi θ φ z * dtu u z + u z * (deriv θ z.1 * φ z.2) := by
  have hψd : Differentiable ℝ (psi θ φ) := (contDiff_psi hθ hφ).differentiable (by simp)
  have hud : Differentiable ℝ u := hu.smooth.differentiable (by simp)
  unfold dtu wprod
  rw [fderiv_fun_mul (hψd z) (hud z)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_psi_time (hθ.differentiable (by simp)) (hφ.differentiable (by simp))]
lemma Lop_lin (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (D1 D1' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (D2 D2' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ) :
    Lop A 0 D1 D2 - c * Lop A 0 D1' D2' = Lop A 0 0 (D2 - c • D2') := by
  unfold Lop
  simp only [map_zero, add_zero, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
end
end LevyEK
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyEK
open LevyKS EthierKurtz
variable {d : ℕ}
lemma combine_live {θ α βb β' A c₁ c₂ cθ B₀ H G η K1 K2 D1n : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hα : 0 ≤ α) (hβb : 0 ≤ βb) (hA : 0 ≤ A) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hB₀ : 0 ≤ B₀) (hη : 0 < η) (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hK1 : K1 ≤ α * (θ * (H + 2 * c₁ * G + c₂ * B₀)) + βb * D1n)
    (hD : D1n ≤ θ * (G + B₀ * c₁))
    (hK2 : K2 ≤ cθ * B₀ + A * (θ * (2 * c₁ * G + c₂ * B₀)))
    (hGη : G ≤ 2 * B₀ / η + η * H) (hβ' : β' = 2 * α * c₁ + βb + 2 * A * c₁) :
    K1 + K2 ≤ θ * ((α + β' * η) * H) + (α * c₂ + βb * c₁ + cθ + A * c₂ + 2 * β' / η) * B₀ := by
  have hβ'0 : 0 ≤ β' := by rw [hβ']; positivity
  have h1 : βb * D1n ≤ βb * (θ * (G + B₀ * c₁)) := mul_le_mul_of_nonneg_left hD hβb
  have h2 : θ * β' * G ≤ θ * β' * (2 * B₀ / η + η * H) :=
    mul_le_mul_of_nonneg_left hGη (by positivity)
  have h3 : θ * ((α * c₂ + βb * c₁ + A * c₂) * B₀) ≤ (α * c₂ + βb * c₁ + A * c₂) * B₀ :=
    mul_le_of_le_one_left (by positivity) hθ1
  have h4 : θ * (β' * (2 * B₀ / η)) ≤ β' * (2 * B₀ / η) :=
    mul_le_of_le_one_left (by positivity) hθ1
  have e : β' * (2 * B₀ / η) = 2 * β' / η * B₀ := by ring
  have e2 : θ * β' * (2 * B₀ / η + η * H) = θ * (β' * (2 * B₀ / η)) + θ * β' * η * H := by ring
  subst hβ'
  nlinarith
section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
theorem pt_bound (hc : CoefHyp a b ν M) {θ : ℝ → ℝ} {φ φ' : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ c₁ c₂ cθ : ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ0 : ∀ t, 0 ≤ θ t) (hθ1 : ∀ t, θ t ≤ 1)
    (hcθ : ∀ t, |deriv θ t| ≤ cθ) (hn : NestCut φ φ' ρ c₁ c₂) (hρ1 : ρ ≤ 1)
    {lam : ℝ} {h u H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hpot : Pot a₀ lam h u H B)
    {B₀ : ℝ} (hB₀ : ∀ z, |u z| ≤ B₀) {Bw : ℝ} (hw : GoodU (wprod θ φ u) Bw)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) (hη1 : η ≤ 1) (y : EuclideanSpace ℝ (Fin d))
    (hloc : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), θ t ≠ 0 → φ' (x + y) = 1 →
      ‖a (t.toNNReal, x) - a₀‖ ≤ ε ∧
        ∫ y' in Metric.closedBall 0 ρ, wt y' ∂(ν (t.toNNReal, x)) ≤ ε)
    {α βb A β' : ℝ} (hα : α = (d : ℝ) ^ 2 / 2 * ε + 2 * ε) (hβb : βb = M + ε + M / (2 * w0 ρ))
    (hA : A = (d : ℝ) ^ 2 / 2 * ‖a₀‖) (hβ' : β' = 2 * α * c₁ + βb + 2 * A * c₁)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    |Kf a b ν a₀ (wprod θ φ u) y z - Kb ν ρ (wprod θ φ u) y z| +
      |psi θ φ (z.1, z.2 + y) * h (z.1, z.2 + y) - hsrc a₀ lam (wprod θ φ u) (z.1, z.2 + y)| ≤
      psi θ φ' (z.1, z.2 + y) * ((α + β' * η) * H (z.1, z.2 + y)) +
        (α * c₂ + βb * c₁ + cθ + A * c₂ + 2 * β' / η) * B₀ := by
  have hM := hc.M_nonneg
  have hρ0 := hn.ρpos
  have hw0 := w0_pos hρ0
  have hc₁ := hn.c₁nn
  have hc₂ := hn.c₂nn
  have hB₀0 : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀ 0)
  have hcθ0 : 0 ≤ cθ := (abs_nonneg _).trans (hcθ 0)
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβb0 : 0 ≤ βb := by rw [hβb]; positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hβ'0 : 0 ≤ β' := by rw [hβ']; positivity
  set t := z.1 with ht
  set xb := z.2 + y with hxb
  set w := wprod θ φ u with hwdef
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => θ t * φ x with hfdef
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u (t, x) with hgdef
  have hφs : ContDiff ℝ ∞ φ := hn.smooth
  have hf2 : ContDiff ℝ 2 f :=
    (contDiff_const.mul hφs).of_le (by exact_mod_cast ENat.LEInfty.out)
  have hg2 : ContDiff ℝ 2 g :=
    (hpot.good.slice_smooth t).of_le (by exact_mod_cast ENat.LEInfty.out)
  have hslice : (fun x => w (t, x)) = fun x => f x * g x := rfl
  have hD1w : D1u w (t, xb) = f xb • fderiv ℝ g xb + g xb • fderiv ℝ f xb := by
    show fderiv ℝ (fun x => w (t, x)) xb = _
    rw [hslice, fderiv_mul_eq hf2 hg2]
  have hD2w : ∀ v v', D2u w (t, xb) v v' = f xb * D2u u (t, xb) v v' +
      fderiv ℝ f xb v * D1u u (t, xb) v' + g xb * fderiv ℝ (fderiv ℝ f) xb v v' +
      D1u u (t, xb) v * fderiv ℝ f xb v' := by
    intro v v'
    show fderiv ℝ (fderiv ℝ (fun x => w (t, x))) xb v v' = _
    rw [hslice, fderiv2_mul_apply hf2 hg2]
    rfl
  have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hDf : ∀ x, fderiv ℝ f x = θ t • fderiv ℝ φ x := fun x => fderiv_const_mul (hφd x) _
  have hD2f : ∀ x, fderiv ℝ (fderiv ℝ f) x = θ t • fderiv ℝ (fderiv ℝ φ) x := by
    intro x
    have e : fderiv ℝ f = fun x => θ t • fderiv ℝ φ x := funext hDf
    rw [e]
    have hφ2 : ContDiff ℝ 2 φ := hφs.of_le (by exact_mod_cast ENat.LEInfty.out)
    exact fderiv_fun_const_smul
      (((hφ2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x) _
  have hθt0 := hθ0 t
  have hDfn : ∀ x, ‖fderiv ℝ f x‖ ≤ θ t * c₁ := fun x => by
    rw [hDf]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hθt0]
    exact mul_le_mul_of_nonneg_left (hn.d1 x) hθt0
  have hD2fn : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ θ t * c₂ := fun x => by
    rw [hD2f]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hθt0]
    exact mul_le_mul_of_nonneg_left (hn.d2 x) hθt0
  have hfle : ∀ x, |f x| ≤ θ t := fun x => by
    simp only [hfdef]
    rw [abs_of_nonneg (mul_nonneg hθt0 (hn.nonneg x))]
    exact mul_le_of_le_one_right hθt0 (hn.le_one x)
  have hgle : ∀ x, |g x| ≤ B₀ := fun x => hB₀ _
  set G := ‖D1u u (t, xb)‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg _
  have hH0 : 0 ≤ H (t, xb) := hpot.Hnn _
  have hpde := hpot.pde (t, xb)
  have hdtw := dtu_wprod hθ hφs hpot.good (t, xb)
  have hwv : w (t, xb) = psi θ φ (t, xb) * u (t, xb) := rfl
  have hpsi : psi θ φ (t, xb) = f xb := rfl
  have hS : psi θ φ (t, xb) * h (t, xb) - hsrc a₀ lam w (t, xb) =
      u (t, xb) * (deriv θ t * φ xb) +
        Lop a₀ 0 0 (D2u w (t, xb) - psi θ φ (t, xb) • D2u u (t, xb)) := by
    have hl := Lop_lin a₀ (D1u w (t, xb)) (D1u u (t, xb)) (D2u w (t, xb)) (D2u u (t, xb))
      (psi θ φ (t, xb))
    unfold hsrc
    rw [hdtw, hwv]
    linear_combination hl + psi θ φ (t, xb) * hpde
  have hent : ∀ i j : Fin d, (D2u w (t, xb) - psi θ φ (t, xb) • D2u u (t, xb))
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ f xb (EuclideanSpace.single i 1) * D1u u (t, xb) (EuclideanSpace.single j 1) +
      g xb * fderiv ℝ (fderiv ℝ f) xb (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      D1u u (t, xb) (EuclideanSpace.single i 1) * fderiv ℝ f xb (EuclideanSpace.single j 1) := by
    intro i j
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hD2w, hpsi]
    ring
  have hθ'φ : |u (t, xb) * (deriv θ t * φ xb)| ≤ cθ * B₀ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hn.nonneg xb)]
    have := hgle xb
    have h1 := hcθ t
    have h2 := hn.le_one xb
    have h3 := hn.nonneg xb
    calc |u (t, xb)| * (|deriv θ t| * φ xb) ≤ B₀ * (cθ * 1) := by
          gcongr
    _ = cθ * B₀ := by ring
  by_cases hlive : θ t ≠ 0 ∧ φ' xb = 1
  ·
    obtain ⟨hθne, hφ'1⟩ := hlive
    obtain ⟨hosc, hsm⟩ := hloc t z.2 hθne hφ'1
    set H₀ := θ t * (H (t, xb) + 2 * c₁ * G + c₂ * B₀) with hH₀
    have hH₀0 : 0 ≤ H₀ := by positivity
    have hd2 : ∀ i j : Fin d, |D2u w (t, xb) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ H₀ := by
      intro i j
      rw [hD2w]
      have t1 : |f xb * D2u u (t, xb) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
          ≤ θ t * H (t, xb) := by
        rw [abs_mul]; exact mul_le_mul (hfle xb) (hpot.Hd2 _ i j) (abs_nonneg _) hθt0
      have t2 : |fderiv ℝ f xb (EuclideanSpace.single i 1) * D1u u (t, xb)
          (EuclideanSpace.single j 1)| ≤ θ t * c₁ * G := by
        rw [abs_mul]
        exact mul_le_mul ((abs_D1_apply_le _ i).trans (hDfn xb)) (abs_D1_apply_le _ j)
          (abs_nonneg _) (by positivity)
      have t3 : |g xb * fderiv ℝ (fderiv ℝ f) xb (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)| ≤ B₀ * (θ t * c₂) := by
        rw [abs_mul]
        exact mul_le_mul (hgle xb) ((abs_D2_apply_le _ i j).trans (hD2fn xb)) (abs_nonneg _)
          hB₀0
      have t4 : |D1u u (t, xb) (EuclideanSpace.single i 1) * fderiv ℝ f xb
          (EuclideanSpace.single j 1)| ≤ G * (θ t * c₁) := by
        rw [abs_mul]
        exact mul_le_mul (abs_D1_apply_le _ i) ((abs_D1_apply_le _ j).trans (hDfn xb))
          (abs_nonneg _) hG0
      calc _ ≤ |f xb * D2u u (t, xb) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| +
            |fderiv ℝ f xb (EuclideanSpace.single i 1) * D1u u (t, xb)
              (EuclideanSpace.single j 1)| +
            |g xb * fderiv ℝ (fderiv ℝ f) xb (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)| +
            |D1u u (t, xb) (EuclideanSpace.single i 1) * fderiv ℝ f xb
              (EuclideanSpace.single j 1)| := by
            refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
              (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        _ ≤ θ t * H (t, xb) + θ t * c₁ * G + B₀ * (θ t * c₂) + G * (θ t * c₁) := by gcongr
        _ = H₀ := by rw [hH₀]; ring
    have htay : ∀ y', ‖y'‖ ≤ ρ → |w (z.1, z.2 + y + y') - w (z.1, z.2 + y) -
        D1u w (z.1, z.2 + y) y'| ≤ ‖y'‖ ^ 2 * H₀ := by
      intro y' hy'
      have e : w (z.1, z.2 + y + y') - w (z.1, z.2 + y) - D1u w (z.1, z.2 + y) y' =
          f (xb + y') * g (xb + y') - f xb * g xb - fderiv ℝ (fun x => f x * g x) xb y' := rfl
      rw [e, taylor_mul_eq hf2 hg2]
      have gT := hpot.Htay t xb y' (hy'.trans hρ1)
      have fT := taylor1 hf2 hD2fn xb y'
      have Δf := abs_sub_le_of_fderiv hf2 hDfn xb y'
      have hDy : |fderiv ℝ g xb y'| ≤ G * ‖y'‖ := by
        rw [← Real.norm_eq_abs]; exact (D1u u (t, xb)).le_opNorm y'
      have hy0 := norm_nonneg y'
      have a1 : |f (xb + y') * (g (xb + y') - g xb - fderiv ℝ g xb y')| ≤
          θ t * (‖y'‖ ^ 2 * H (t, xb)) := by
        rw [abs_mul (f (xb + y'))]; exact mul_le_mul (hfle _) gT (abs_nonneg _) hθt0
      have a2 : |g xb * (f (xb + y') - f xb - fderiv ℝ f xb y')| ≤
          B₀ * (θ t * c₂ * ‖y'‖ ^ 2) := by
        rw [abs_mul (g xb)]; exact mul_le_mul (hgle _) fT (abs_nonneg _) hB₀0
      have a3 : |(f (xb + y') - f xb) * fderiv ℝ g xb y'| ≤ θ t * c₁ * ‖y'‖ * (G * ‖y'‖) := by
        rw [abs_mul (f (xb + y') - f xb)]
        exact mul_le_mul Δf hDy (abs_nonneg _) (by positivity)
      have a4 := abs_add_le (f (xb + y') * (g (xb + y') - g xb - fderiv ℝ g xb y') +
        g xb * (f (xb + y') - f xb - fderiv ℝ f xb y')) ((f (xb + y') - f xb) * fderiv ℝ g xb y')
      have a5 := abs_add_le (f (xb + y') * (g (xb + y') - g xb - fderiv ℝ g xb y'))
        (g xb * (f (xb + y') - f xb - fderiv ℝ f xb y'))
      have a6 : 0 ≤ θ t * c₁ * G * ‖y'‖ ^ 2 := by positivity
      have e2 : θ t * c₁ * ‖y'‖ * (G * ‖y'‖) = θ t * c₁ * G * ‖y'‖ ^ 2 := by ring
      have e3 : ‖y'‖ ^ 2 * H₀ = θ t * (‖y'‖ ^ 2 * H (t, xb)) + B₀ * (θ t * c₂ * ‖y'‖ ^ 2) +
          2 * (θ t * c₁ * G * ‖y'‖ ^ 2) := by rw [hH₀]; ring
      rw [e3]
      linarith
    have hK := abs_Kf_sub_Kb_pt (a₀ := a₀) hc hw hρ0 hρ1 y z hH₀0 hd2 htay
    have hbq := (hc.bd (z.1.toNNReal, z.2)).2
    have hMq := hc.nbd (z.1.toNNReal, z.2)
    have hεj0 : 0 ≤ ∫ y' in Metric.closedBall 0 ρ, wt y' ∂(ν (z.1.toNNReal, z.2)) :=
      setIntegral_nonneg measurableSet_closedBall fun y' _ => wt_nonneg y'
    have hD1n : ‖D1u w (z.1, z.2 + y)‖ ≤ θ t * (G + B₀ * c₁) := by
      show ‖D1u w (t, xb)‖ ≤ _
      rw [hD1w]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |f xb| * ‖fderiv ℝ g xb‖ + |g xb| * ‖fderiv ℝ f xb‖ ≤ θ t * G + B₀ * (θ t * c₁) :=
            add_le_add (mul_le_mul (hfle xb) le_rfl (norm_nonneg _) hθt0)
              (mul_le_mul (hgle xb) (hDfn xb) (norm_nonneg _) hB₀0)
        _ = _ := by ring
    have hK1 : |Kf a b ν a₀ w y z - Kb ν ρ w y z| ≤
        α * (θ t * (H (t, xb) + 2 * c₁ * G + c₂ * B₀)) + βb * ‖D1u w (z.1, z.2 + y)‖ := by
      refine hK.trans (add_le_add ?_ ?_)
      · rw [hα]
        refine mul_le_mul_of_nonneg_right ?_ hH₀0
        have : (d : ℝ) ^ 2 / 2 * ‖a (z.1.toNNReal, z.2) - a₀‖ ≤ (d : ℝ) ^ 2 / 2 * ε :=
          mul_le_mul_of_nonneg_left hosc (by positivity)
        linarith
      · rw [hβb]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have : (∫ y', wt y' ∂(ν (z.1.toNNReal, z.2))) / (2 * w0 ρ) ≤ M / (2 * w0 ρ) :=
          div_le_div_of_nonneg_right hMq (by positivity)
        linarith
    have hK2 : |psi θ φ (t, xb) * h (t, xb) - hsrc a₀ lam w (t, xb)| ≤
        cθ * B₀ + A * (θ t * (2 * c₁ * G + c₂ * B₀)) := by
      rw [hS]
      refine (abs_add_le _ _).trans (add_le_add hθ'φ ?_)
      have hL := abs_Lop_le' a₀ 0 0 (D2u w (t, xb) - psi θ φ (t, xb) • D2u u (t, xb))
        (H := θ t * (2 * c₁ * G + c₂ * B₀)) (fun i j => by
          rw [hent]
          have t2 : |fderiv ℝ f xb (EuclideanSpace.single i 1) * D1u u (t, xb)
              (EuclideanSpace.single j 1)| ≤ θ t * c₁ * G := by
            rw [abs_mul]
            exact mul_le_mul ((abs_D1_apply_le _ i).trans (hDfn xb)) (abs_D1_apply_le _ j)
              (abs_nonneg _) (by positivity)
          have t3 : |g xb * fderiv ℝ (fderiv ℝ f) xb (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)| ≤ B₀ * (θ t * c₂) := by
            rw [abs_mul]
            exact mul_le_mul (hgle xb) ((abs_D2_apply_le _ i j).trans (hD2fn xb))
              (abs_nonneg _) hB₀0
          have t4 : |D1u u (t, xb) (EuclideanSpace.single i 1) * fderiv ℝ f xb
              (EuclideanSpace.single j 1)| ≤ G * (θ t * c₁) := by
            rw [abs_mul]
            exact mul_le_mul (abs_D1_apply_le _ i) ((abs_D1_apply_le _ j).trans (hDfn xb))
              (abs_nonneg _) hG0
          calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ θ t * c₁ * G + B₀ * (θ t * c₂) + G * (θ t * c₁) := by gcongr
            _ = _ := by ring)
      simp only [norm_zero, mul_zero, add_zero] at hL
      rw [hA]; linarith
    have hGη : G ≤ 2 * B₀ / η + η * H (t, xb) :=
      grad_le_of_taylor hη hη1 hgle xb (fun y' hy' => hpot.Htay t xb y' hy') hH0
    have hfin := combine_live hθt0 (hθ1 t) hα0 hβb0 hA0 hc₁ hc₂ hB₀0 hη hH0 hG0 hK1 hD1n hK2 hGη
      hβ'
    have hp' : psi θ φ' (z.1, z.2 + y) = θ t := by
      show θ t * φ' xb = θ t
      rw [hφ'1, mul_one]
    rw [hp']
    exact hfin
  ·
    have hdead : f xb = 0 ∧ fderiv ℝ f xb = 0 ∧ fderiv ℝ (fderiv ℝ f) xb = 0 ∧
        ∀ y', ‖y'‖ ≤ ρ → f (xb + y') = 0 := by
      by_cases hθz : θ t = 0
      · refine ⟨by simp [hfdef, hθz], by rw [hDf, hθz, zero_smul],
          by rw [hD2f, hθz, zero_smul], fun y' _ => by simp [hfdef, hθz]⟩
      · have hφ' : φ' xb ≠ 1 := fun h1 => hlive ⟨hθz, h1⟩
        obtain ⟨v1, v2, v3⟩ := hn.van xb hφ'
        refine ⟨by simp [hfdef, v1], by rw [hDf, v2, smul_zero],
          by rw [hD2f, v3, smul_zero], fun y' hy' => ?_⟩
        by_contra hne
        apply hφ'
        refine hn.near xb y' hy' ?_
        intro h0
        apply hne
        simp [hfdef, h0]
    obtain ⟨d1, d2, d3, d4⟩ := hdead
    have hD1w0 : D1u w (t, xb) = 0 := by rw [hD1w, d1, d2]; simp
    have hd2 : ∀ i j : Fin d, |D2u w (t, xb) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ 0 := by
      intro i j; rw [hD2w, d1, d2, d3]; simp
    have htay : ∀ y', ‖y'‖ ≤ ρ → |w (z.1, z.2 + y + y') - w (z.1, z.2 + y) -
        D1u w (z.1, z.2 + y) y'| ≤ ‖y'‖ ^ 2 * 0 := by
      intro y' hy'
      have e : w (z.1, z.2 + y + y') - w (z.1, z.2 + y) - D1u w (z.1, z.2 + y) y' =
          f (xb + y') * g (xb + y') - f xb * g xb - D1u w (t, xb) y' := rfl
      rw [e, d4 y' hy', d1, hD1w0]; simp
    have hK := abs_Kf_sub_Kb_pt (a₀ := a₀) hc hw hρ0 hρ1 y z le_rfl hd2 htay
    have hD0 : D1u w (z.1, z.2 + y) = 0 := hD1w0
    rw [hD0, norm_zero, mul_zero, mul_zero, add_zero] at hK
    have hK2 : |psi θ φ (t, xb) * h (t, xb) - hsrc a₀ lam w (t, xb)| ≤ cθ * B₀ := by
      rw [hS]
      have hLz : Lop a₀ 0 0 (D2u w (t, xb) - psi θ φ (t, xb) • D2u u (t, xb)) = 0 := by
        have hL := abs_Lop_le' a₀ 0 0 (D2u w (t, xb) - psi θ φ (t, xb) • D2u u (t, xb))
          (H := 0) (fun i j => by rw [hent, d2, d3]; simp)
        simp only [norm_zero, mul_zero, add_zero] at hL
        exact abs_nonpos_iff.1 hL
      rw [hLz, add_zero]
      exact hθ'φ
    have hp0 : 0 ≤ psi θ φ' (z.1, z.2 + y) * ((α + β' * η) * H (z.1, z.2 + y)) := by
      have := hn.nonneg' xb
      have : 0 ≤ psi θ φ' (z.1, z.2 + y) := mul_nonneg hθt0 this
      positivity
    have hΓ : cθ * B₀ ≤ (α * c₂ + βb * c₁ + cθ + A * c₂ + 2 * β' / η) * B₀ := by
      apply mul_le_mul_of_nonneg_right _ hB₀0
      have : 0 ≤ α * c₂ + βb * c₁ + A * c₂ + 2 * β' / η := by positivity
      linarith
    linarith
end
end LevyEK
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyEK
open LevyKS EthierKurtz
variable {d : ℕ}
section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
lemma BM_psi_mul {θ : ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) (hθ0 : ∀ t, 0 ≤ θ t) (hθ1 : ∀ t, θ t ≤ 1) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x, φ x ≤ 1) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hg : BM g C) :
    BM (fun z => psi θ φ z * g z) C := by
  refine ⟨((hθ.comp continuous_fst).mul (hφ.comp continuous_snd)).measurable.mul hg.meas,
    fun z => ?_⟩
  rw [abs_mul]
  have h1 : |psi θ φ z| ≤ 1 := by
    unfold psi
    rw [abs_of_nonneg (mul_nonneg (hθ0 _) (hφ0 _))]
    exact mul_le_one₀ (hθ1 _) (hφ0 _) (hφ1 _)
  calc |psi θ φ z| * |g z| ≤ 1 * C := mul_le_mul h1 (hg.bound z) (abs_nonneg _) zero_le_one
    _ = C := one_mul _
lemma abs_psi_le {θ : ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ0 : ∀ t, 0 ≤ θ t)
    (hθ1 : ∀ t, θ t ≤ 1) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : 0 ≤ psi θ φ z ∧ psi θ φ z ≤ 1 :=
  ⟨mul_nonneg (hθ0 _) (hφ0 _), mul_le_one₀ (hθ1 _) (hφ0 _) (hφ1 _)⟩
theorem lam_level {Ω : Type} [MeasurableSpace Ω] (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {θ : ℝ → ℝ} {φ φ' : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ c₁ c₂ cθ : ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθ0 : ∀ t, 0 ≤ θ t)
    (hθ1 : ∀ t, θ t ≤ 1) (hcθ : ∀ t, |deriv θ t| ≤ cθ) (hn : NestCut φ φ' ρ c₁ c₂)
    (hφc : HasCompactSupport φ) (hρ1 : ρ ≤ 1)
    {h u H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hpot : Pot a₀ 1 h u H B)
    {Bh : ℝ} (hh : BM h Bh)
    {B₀ : ℝ} (hB₀ : ∀ z, |u z| ≤ B₀)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) (hη1 : η ≤ 1) (y : EuclideanSpace ℝ (Fin d))
    (hloc : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), θ t ≠ 0 → φ' (x + y) = 1 →
      ‖a (t.toNNReal, x) - a₀‖ ≤ ε ∧
        ∫ y' in Metric.closedBall 0 ρ, wt y' ∂(ν (t.toNNReal, x)) ≤ ε)
    {α βb A β' : ℝ} (hα : α = (d : ℝ) ^ 2 / 2 * ε + 2 * ε) (hβb : βb = M + ε + M / (2 * w0 ρ))
    (hA : A = (d : ℝ) ^ 2 / 2 * ‖a₀‖) (hβ' : β' = 2 * α * c₁ + βb + 2 * A * c₁) :
    |Lam 1 P X (shiftf (fun z => psi θ φ z * h z) y)| ≤
      (1 + 2 * M / w0 ρ + (α * c₂ + βb * c₁ + cθ + A * c₂ + 2 * β' / η)) * B₀ +
        Lam 1 P X (shiftf (fun z => psi θ φ' z * ((α + β' * η) * H z)) y) := by
  have hXm := hX.1
  have hM := hc.M_nonneg
  have hρ0 := hn.ρpos
  have hw0 := w0_pos hρ0
  have hB₀0 : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀ 0)
  have hcθ0 : 0 ≤ cθ := (abs_nonneg _).trans (hcθ 0)
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβb0 : 0 ≤ βb := by rw [hβb]; positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hβ'0 : 0 ≤ β' := by rw [hβ']; have := hn.c₁nn; positivity
  have hc₁ := hn.c₁nn
  have hc₂ := hn.c₂nn
  set Γ := α * c₂ + βb * c₁ + cθ + A * c₂ + 2 * β' / η with hΓ
  have hΓ0 : 0 ≤ Γ := by rw [hΓ]; positivity
  set κ := α + β' * η with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hφs := hn.smooth
  obtain ⟨Bw, hw⟩ := goodU_wprod hθ hθc hφs hφc hpot.good
  set w := wprod θ φ u with hwdef
  have hBw := hw.B_nonneg
  have hψ01 := abs_psi_le hθ0 hθ1 hn.nonneg hn.le_one
  have hψ'01 := abs_psi_le hθ0 hθ1 hn.nonneg' hn.le_one'
  have hwB : ∀ z, |w z| ≤ B₀ := fun z => by
    show |psi θ φ z * u z| ≤ B₀
    rw [abs_mul, abs_of_nonneg (hψ01 z).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hψ01 z).2).trans (hB₀ z)
  set Cs := Bw + (d : ℝ) ^ 2 / 2 * ‖a₀‖ * Bw + Bw with hCs
  have hsBM : BM (hsrc a₀ 1 w) Cs := by
    refine ⟨?_, fun z => ?_⟩
    · unfold hsrc
      refine (((hw.dtu_smooth.continuous.measurable).add (measurable_Lop measurable_const
        measurable_const hw.continuous_D1u.measurable hw.continuous_D2u.measurable)).sub
        (measurable_const.mul hw.smooth.continuous.measurable)).neg
    · unfold hsrc
      rw [abs_neg]
      have h1 := hw.dtu_abs_le z
      have h2 := abs_Lop_le a₀ 0 (D1u w z) (D2u w z)
      have h3 : ‖D2u w z‖ ≤ Bw := (hw.slice_bd z.1 z.2).2.2
      have h4 := hw.abs_le z
      simp only [norm_zero, mul_zero, add_zero] at h2
      have h5 : (d : ℝ) ^ 2 / 2 * ‖a₀‖ * ‖D2u w z‖ ≤ (d : ℝ) ^ 2 / 2 * ‖a₀‖ * Bw :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      calc |dtu w z + Lop a₀ 0 (D1u w z) (D2u w z) - 1 * w z|
          ≤ |dtu w z| + |Lop a₀ 0 (D1u w z) (D2u w z)| + |1 * w z| := by
            refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ Cs := by rw [hCs, one_mul]; linarith
  have hpde : ∀ z, dtu w z + Lop a₀ 0 (D1u w z) (D2u w z) - 1 * w z = - hsrc a₀ 1 w z := by
    intro z; unfold hsrc; ring
  have hid := lam_shift_identity' hc hX one_pos hw hpde hsBM y
  have hψh : BM (fun z => psi θ φ z * h z) Bh :=
    BM_psi_mul hθ.continuous hφs.continuous hθ0 hθ1 hn.nonneg hn.le_one hh
  set D : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    psi θ φ (z.1, z.2 + y) * h (z.1, z.2 + y) - hsrc a₀ 1 w (z.1, z.2 + y) with hD
  have hDBM : BM D (Bh + Cs) :=
    ⟨(hψh.shift y).meas.sub (hsBM.shift y).meas, fun z =>
      (abs_sub _ _).trans (add_le_add ((hψh.shift y).bound z) ((hsBM.shift y).bound z))⟩
  have hKf := BM_Kf (a₀ := a₀) hc hw y
  have hKb : BM (Kb ν ρ w y) ((2 * B₀ / w0 ρ) * M) :=
    ⟨measurable_Kb hc hw hρ0 y, abs_Kb_le hc hwB hρ0 hc.nbd y⟩
  have hKd : BM (fun z => Kf a b ν a₀ w y z - Kb ν ρ w y z)
      (Kg d M Bw + ((d : ℝ) ^ 2 / 2) * ‖a₀‖ * Bw + (2 * B₀ / w0 ρ) * M) :=
    ⟨hKf.meas.sub hKb.meas, fun z => (abs_sub _ _).trans (add_le_add (hKf.bound z) (hKb.bound z))⟩
  have hE2 : BM (fun z => (Kf a b ν a₀ w y z - Kb ν ρ w y z) + D z)
      (Kg d M Bw + ((d : ℝ) ^ 2 / 2) * ‖a₀‖ * Bw + (2 * B₀ / w0 ρ) * M + (Bh + Cs)) :=
    ⟨hKd.meas.add hDBM.meas, fun z => (abs_add_le _ _).trans (add_le_add (hKd.bound z) (hDBM.bound z))⟩
  have hHBM : BM (fun z => psi θ φ' z * (κ * H z)) (κ * B) := by
    refine BM_psi_mul hθ.continuous hn.cont' hθ0 hθ1 hn.nonneg' hn.le_one' ⟨measurable_const.mul
      hpot.Hmeas, fun z => ?_⟩
    rw [abs_of_nonneg (mul_nonneg hκ0 (hpot.Hnn z))]
    exact mul_le_mul_of_nonneg_left (hpot.Hle z) hκ0
  have hcst : BM (fun _ : ℝ × EuclideanSpace ℝ (Fin d) => Γ * B₀) (Γ * B₀) :=
    ⟨measurable_const, fun z => by rw [abs_of_nonneg (by positivity)]⟩
  have hcmp : BM (fun z => shiftf (fun z => psi θ φ' z * (κ * H z)) y z + Γ * B₀)
      (κ * B + Γ * B₀) :=
    ⟨(hHBM.shift y).meas.add measurable_const, fun z =>
      (abs_add_le _ _).trans (add_le_add ((hHBM.shift y).bound z) (hcst.bound z))⟩
  have e1 : Lam 1 P X (shiftf (fun z => psi θ φ z * h z) y) =
      Lam 1 P X (shiftf (hsrc a₀ 1 w) y) + Lam 1 P X D := by
    rw [← Lam_add one_pos hXm (hsBM.shift y) hDBM]
    congr 1; funext z; simp only [shiftf, hD]; ring
  have e2 : Lam 1 P X (Kf a b ν a₀ w y) =
      Lam 1 P X (Kb ν ρ w y) + Lam 1 P X (fun z => Kf a b ν a₀ w y z - Kb ν ρ w y z) := by
    rw [← Lam_add one_pos hXm hKb hKd]
    congr 1; funext z; ring
  have e3 : Lam 1 P X (fun z => Kf a b ν a₀ w y z - Kb ν ρ w y z) + Lam 1 P X D =
      Lam 1 P X (fun z => (Kf a b ν a₀ w y z - Kb ν ρ w y z) + D z) :=
    (Lam_add one_pos hXm hKd hDBM).symm
  have e4 : Lam 1 P X (fun z => shiftf (fun z => psi θ φ' z * (κ * H z)) y z + Γ * B₀) =
      Lam 1 P X (shiftf (fun z => psi θ φ' z * (κ * H z)) y) +
        Lam 1 P X (fun _ => Γ * B₀) :=
    Lam_add one_pos hXm (hHBM.shift y) hcst
  have b1 : |∫ w', w (0, X 0 w' + y) ∂P| ≤ B₀ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B₀) (Eventually.of_forall fun w' => ?_)).trans
      (by simp)
    rw [Real.norm_eq_abs]; exact hwB _
  have b2 : |Lam 1 P X (Kb ν ρ w y)| ≤ (2 * B₀ / w0 ρ) * M / 1 := abs_Lam_le one_pos hXm hKb
  have b3 : |Lam 1 P X (fun z => (Kf a b ν a₀ w y z - Kb ν ρ w y z) + D z)| ≤
      Lam 1 P X (fun z => shiftf (fun z => psi θ φ' z * (κ * H z)) y z + Γ * B₀) := by
    refine abs_Lam_le_Lam one_pos hXm hE2 hcmp (fun z => ?_)
    refine (abs_add_le _ _).trans ?_
    have := pt_bound hc hθ hθ0 hθ1 hcθ hn hρ1 hpot hB₀ hw hε hη hη1 y hloc hα hβb hA hβ' z
    simp only [shiftf, hD]
    exact this
  have b4 : |Lam 1 P X (fun _ => Γ * B₀)| ≤ Γ * B₀ / 1 := abs_Lam_le one_pos hXm hcst
  rw [e1, hid, e2, add_assoc, add_assoc, e3] at *
  rw [e4] at b3
  have e5 : (2 * B₀ / w0 ρ) * M / 1 = 2 * M / w0 ρ * B₀ := by field_simp
  rw [e5] at b2
  rw [div_one] at b4
  have hfin : |∫ w', w (0, X 0 w' + y) ∂P + (Lam 1 P X (Kb ν ρ w y) +
      Lam 1 P X (fun z => (Kf a b ν a₀ w y z - Kb ν ρ w y z) + D z))| ≤
      |∫ w', w (0, X 0 w' + y) ∂P| + |Lam 1 P X (Kb ν ρ w y)| +
        |Lam 1 P X (fun z => (Kf a b ν a₀ w y z - Kb ν ρ w y z) + D z)| := by
    refine (abs_add_le _ _).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (abs_add_le _ _)
  have hb4' := (le_abs_self _).trans b4
  linarith
theorem Ld_level {Ω : Type} [MeasurableSpace Ω] (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {θ : ℝ → ℝ} {φ φ' : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ c₁ c₂ cθ : ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθ0 : ∀ t, 0 ≤ θ t)
    (hθ1 : ∀ t, θ t ≤ 1) (hcθ : ∀ t, |deriv θ t| ≤ cθ) (hn : NestCut φ φ' ρ c₁ c₂)
    (hφc : HasCompactSupport φ) (hρ1 : ρ ≤ 1)
    {h u H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hpot : Pot a₀ 1 h u H B)
    {Bh : ℝ} (hh : BM h Bh)
    {B₀ : ℝ} (hB₀ : ∀ z, |u z| ≤ B₀)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) (hη1 : η ≤ 1)
    {ρm : EuclideanSpace ℝ (Fin d) → ℝ} (hρm : Integrable ρm) (hρm0 : ∀ y, 0 ≤ ρm y)
    (hρm1 : ∫ y, ρm y = 1)
    (hloc : ∀ y, ρm y ≠ 0 → ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), θ t ≠ 0 → φ' (x + y) = 1 →
      ‖a (t.toNNReal, x) - a₀‖ ≤ ε ∧
        ∫ y' in Metric.closedBall 0 ρ, wt y' ∂(ν (t.toNNReal, x)) ≤ ε)
    {α βb A β' : ℝ} (hα : α = (d : ℝ) ^ 2 / 2 * ε + 2 * ε) (hβb : βb = M + ε + M / (2 * w0 ρ))
    (hA : A = (d : ℝ) ^ 2 / 2 * ‖a₀‖) (hβ' : β' = 2 * α * c₁ + βb + 2 * A * c₁) :
    |Ld 1 P X ρm (fun z => psi θ φ z * h z)| ≤
      (1 + 2 * M / w0 ρ + (α * c₂ + βb * c₁ + cθ + A * c₂ + 2 * β' / η)) * B₀ +
        Ld 1 P X ρm (fun z => psi θ φ' z * ((α + β' * η) * H z)) := by
  have hXm := hX.1
  have hρ0 := hn.ρpos
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβb0 : 0 ≤ βb := by rw [hβb]; have := hc.M_nonneg; have := w0_pos hρ0; positivity
  have hβ'0 : 0 ≤ β' := by
    rw [hβ']; have := hn.c₁nn; have : 0 ≤ A := by rw [hA]; positivity
    positivity
  have hκ0 : 0 ≤ α + β' * η := by positivity
  have hψh : BM (fun z => psi θ φ z * h z) Bh :=
    BM_psi_mul hθ.continuous hn.smooth.continuous hθ0 hθ1 hn.nonneg hn.le_one hh
  have hHBM : BM (fun z => psi θ φ' z * ((α + β' * η) * H z)) ((α + β' * η) * B) := by
    refine BM_psi_mul hθ.continuous hn.cont' hθ0 hθ1 hn.nonneg' hn.le_one' ⟨measurable_const.mul
      hpot.Hmeas, fun z => ?_⟩
    rw [abs_of_nonneg (mul_nonneg hκ0 (hpot.Hnn z))]
    exact mul_le_mul_of_nonneg_left (hpot.Hle z) hκ0
  set Ctot := (1 + 2 * M / w0 ρ + (α * c₂ + βb * c₁ + cθ + A * c₂ + 2 * β' / η)) * B₀
  have hy : ∀ y, ρm y * |Lam 1 P X (shiftf (fun z => psi θ φ z * h z) y)| ≤
      ρm y * Ctot + ρm y * Lam 1 P X (shiftf (fun z => psi θ φ' z * ((α + β' * η) * H z)) y) := by
    intro y
    by_cases hy0 : ρm y = 0
    · simp [hy0]
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (lam_level hc hX hθ hθc hθ0 hθ1 hcθ hn hφc hρ1 hpot hh hB₀
        hε hη hη1 y (hloc y hy0) hα hβb hA hβ') (hρm0 y)
  unfold Ld
  have hI1 := Ld_integrable (P := P) one_pos hXm hρm hψh
  have hI2 := Ld_integrable (P := P) one_pos hXm hρm hHBM
  calc |∫ y, ρm y * Lam 1 P X (shiftf (fun z => psi θ φ z * h z) y)|
      ≤ ∫ y, |ρm y * Lam 1 P X (shiftf (fun z => psi θ φ z * h z) y)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, (ρm y * Ctot +
          ρm y * Lam 1 P X (shiftf (fun z => psi θ φ' z * ((α + β' * η) * H z)) y)) := by
        refine integral_mono hI1.abs ((hρm.mul_const _).add hI2) (fun y => ?_)
        simp only
        rw [abs_mul, abs_of_nonneg (hρm0 y)]
        exact hy y
    _ = Ctot + ∫ y, ρm y *
          Lam 1 P X (shiftf (fun z => psi θ φ' z * ((α + β' * η) * H z)) y) := by
        rw [integral_add (hρm.mul_const _) hI2, integral_mul_const, hρm1, one_mul]
end
def JAProp (d : ℕ) (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (p C₁ C₂ C e : ℝ) : Prop :=
  ∀ lam : ℝ, 1 ≤ lam →
    ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
    ∃ u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ u ∧
      (∃ B : ℝ, ∀ k : ℕ, k ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ B) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        deriv (fun s => u (s, x)) t +
          EthierKurtz.diffusionOperator (fun _ => a₀) (fun _ => 0) (fun y => u (t, y)) x -
          lam * u (t, x) = - h (t, x)) ∧
      (∀ z, ENNReal.ofReal |u z| ≤
        ENNReal.ofReal (C * lam ^ (-e)) * eLpNorm h (ENNReal.ofReal p) volume) ∧
      eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (fun x => u (z.1, x)) z.2‖)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal p) volume ∧
      ∃ H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable H ∧ (∀ z, 0 ≤ H z) ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
          |fderiv ℝ (fun y => fderiv ℝ (fun y' => u (t, y')) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)| ≤ H (t, x)) ∧
        (∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ 1 →
          |u (t, x + y) - u (t, x) - fderiv ℝ (fun x' => u (t, x')) x y| ≤ ‖y‖ ^ 2 * H (t, x)) ∧
        eLpNorm H (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal p) volume
lemma pot_of_JA {a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {p C₁ C₂ C e : ℝ} (hC : 0 ≤ C) (hJA : JAProp d a₀ p C₁ C₂ C e) {lam : ℝ} (hlam : 1 ≤ lam)
    {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    ∃ u H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ∃ B : ℝ, Pot a₀ lam h u H B ∧
      (∀ z, |u z| ≤ C * lam ^ (-e) * (eLpNorm h (ENNReal.ofReal p) volume).toReal) ∧
      eLpNorm (fun z => ‖D1u u z‖) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal p) volume ∧
      eLpNorm H (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal p) volume := by
  obtain ⟨u, hu, ⟨B, hB⟩, hpde, hsup, hgrad, H, hHm, hH0, hHd2, hHtay, hHn⟩ :=
    hJA lam hlam h hh hhc
  have hgood : GoodU u B := ⟨hu, hB⟩
  have hB0 := hgood.B_nonneg
  have hNfin : eLpNorm h (ENNReal.ofReal p) volume ≠ ⊤ :=
    (hh.continuous.memLp_of_hasCompactSupport hhc).eLpNorm_lt_top.ne
  refine ⟨u, fun z => min (H z) B, B, ⟨hgood, ?_, hHm.min measurable_const,
    fun z => le_min (hH0 z) hB0, fun z => min_le_right _ _, ?_, ?_⟩, ?_, hgrad, ?_⟩
  · intro z
    obtain ⟨t, x⟩ := z
    have := hpde t x
    rw [(hgood.hasDerivAt_time t x).deriv, diffOp_eq _ _
      ((hgood.slice_smooth t).of_le (by exact_mod_cast ENat.LEInfty.out)) x] at this
    exact this
  · intro z i j
    obtain ⟨t, x⟩ := z
    have hf2 : ContDiff ℝ 2 (fun y => u (t, y)) :=
      (hgood.slice_smooth t).of_le (by exact_mod_cast ENat.LEInfty.out)
    refine le_min ?_ ?_
    · have := hHd2 t x i j
      rwa [fderiv_fderiv_apply hf2] at this
    · have hD2 : ‖D2u u (t, x)‖ ≤ B := (hgood.slice_bd t x).2.2
      rw [← Real.norm_eq_abs]
      refine ((D2u u (t, x) (EuclideanSpace.single i 1)).le_opNorm _).trans ?_
      refine (mul_le_mul_of_nonneg_right ((D2u u (t, x)).le_opNorm _) (norm_nonneg _)).trans ?_
      simpa using hD2
  · intro t x y hy
    rw [mul_min_of_nonneg _ _ (sq_nonneg ‖y‖)]
    refine le_min (hHtay t x y hy) ?_
    have hf2 : ContDiff ℝ 2 (fun y => u (t, y)) :=
      (hgood.slice_smooth t).of_le (by exact_mod_cast ENat.LEInfty.out)
    have := taylor1 hf2 (fun x => (hgood.slice_bd t x).2.2) x y
    rw [mul_comm] at this
    exact this
  · intro z
    have := hsup z
    rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  · refine (eLpNorm_mono fun z => ?_).trans hHn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_min (hH0 z) hB0),
      abs_of_nonneg (hH0 z)]
    exact min_le_left _ _
end LevyEK
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyEK
open LevyKS EthierKurtz
variable {d : ℕ}
theorem nested_iter {p : ℝ} (hp : 1 ≤ p)
    (F : ℕ → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (hsub : ∀ k φ ψ C D, BM φ C → BM ψ D → F k (fun z => φ z - ψ z) = F k φ - F k ψ)
    {A γ τ K : ℝ} (hA : 0 ≤ A) (hγ : 1 ≤ γ) (hτ : 0 ≤ τ) (hτγ : τ * γ ≤ 1 / 2) (hK : 0 ≤ K)
    (hS : ∀ k φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F k φ| ≤ K * (eLpNorm φ (ENNReal.ofReal p) volume).toReal)
    (hstep : ∀ k (h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ G Bg, BM G Bg ∧ eLpNorm G (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal τ * eLpNorm h (ENNReal.ofReal p) volume ∧
        |F k h| ≤ A * γ ^ k * (eLpNorm h (ENNReal.ofReal p) volume).toReal + |F (k + 1) G|) :
    ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F 0 φ| ≤ 2 * A * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
  set pp := ENNReal.ofReal p with hpp
  have hpp1 : 1 ≤ pp := by rw [hpp]; simpa using ENNReal.ofReal_le_ofReal hp
  have hpptop : pp ≠ ⊤ := ENNReal.ofReal_ne_top
  have hτ1 : τ ≤ 1 / 2 := by nlinarith
  have hτpow : ∀ m : ℕ, τ ^ m ≤ 1 := fun m => pow_le_one₀ hτ (by linarith)
  have key : ∀ m : ℕ, ∀ k φ C, BM φ C → eLpNorm φ pp volume ≠ ⊤ →
      |F k φ| ≤ (2 * A * γ ^ k + K * τ ^ m) * (eLpNorm φ pp volume).toReal := by
    intro m
    induction m with
    | zero =>
      intro k φ C hφ hfin
      refine (hS k φ C hφ hfin).trans ?_
      have : 0 ≤ 2 * A * γ ^ k := by positivity
      have hN : 0 ≤ (eLpNorm φ pp volume).toReal := ENNReal.toReal_nonneg
      simp only [pow_zero, mul_one]
      nlinarith
    | succ m ih =>
      intro k φ C hφ hfin
      have hmem : MemLp φ pp volume := ⟨hφ.meas.aestronglyMeasurable, lt_top_iff_ne_top.2 hfin⟩
      set N := (eLpNorm φ pp volume).toReal with hN
      have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
      have hγk : 1 ≤ γ ^ k := one_le_pow₀ hγ
      set c := 2 * A * γ ^ k + K * τ ^ (m + 1) with hc
      have hc0 : 0 ≤ c := by positivity
      refine le_of_forall_pos_le_add fun η hη => ?_
      have hη' : 0 < η / (K + c + 1) := by positivity
      obtain ⟨h, hhc, hhs, hhd⟩ := hmem.exist_eLpNorm_sub_le hpptop hpp1 hη'
      obtain ⟨Bh, hBh⟩ := hhs.continuous.bounded_above_of_compact_support hhc
      have hhBM : BM h Bh := ⟨hhs.continuous.measurable, fun z => by
        simpa [Real.norm_eq_abs] using hBh z⟩
      have hdBM : BM (fun z => φ z - h z) (C + Bh) := ⟨hφ.meas.sub hhBM.meas, fun z =>
        (abs_sub _ _).trans (add_le_add (hφ.bound z) (hhBM.bound z))⟩
      obtain ⟨G, Bg, hG, hGn, hFh⟩ := hstep k h hhs hhc
      have hd : eLpNorm (fun z => φ z - h z) pp volume ≤ ENNReal.ofReal (η / (K + c + 1)) := hhd
      have hdfin : eLpNorm (fun z => φ z - h z) pp volume ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
      have hh : eLpNorm h pp volume ≤ eLpNorm φ pp volume +
          eLpNorm (fun z => φ z - h z) pp volume := by
        have e : h = fun z => φ z - (φ z - h z) := by funext z; ring
        conv_lhs => rw [e]
        exact eLpNorm_sub_le hφ.meas.aestronglyMeasurable hdBM.meas.aestronglyMeasurable hpp1
      have hhfin : eLpNorm h pp volume ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hdfin⟩) hh
      have hGfin : eLpNorm G pp volume ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hhfin) hGn
      have rd : (eLpNorm (fun z => φ z - h z) pp volume).toReal ≤ η / (K + c + 1) := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
        rwa [ENNReal.toReal_ofReal hη'.le] at this
      have rh : (eLpNorm h pp volume).toReal ≤ N + η / (K + c + 1) := by
        have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, hdfin⟩) hh
        rw [ENNReal.toReal_add hfin hdfin] at this
        linarith
      have rG : (eLpNorm G pp volume).toReal ≤ τ * (eLpNorm h pp volume).toReal := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hhfin) hGn
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ] at this
      have hsplit : F k φ = F k (fun z => φ z - h z) + F k h := by
        rw [hsub k φ h C Bh hφ hhBM]; ring
      have e1 := hS k _ _ hdBM hdfin
      have e2 := ih (k + 1) G Bg hG hGfin
      have hNh : 0 ≤ (eLpNorm h pp volume).toReal := ENNReal.toReal_nonneg
      have hNG : 0 ≤ (eLpNorm G pp volume).toReal := ENNReal.toReal_nonneg
      have hcoef : (2 * A * γ ^ (k + 1) + K * τ ^ m) * τ ≤ A * γ ^ k + K * τ ^ (m + 1) := by
        have : 2 * A * γ ^ (k + 1) * τ ≤ A * γ ^ k := by
          rw [pow_succ]
          have : 2 * A * γ ^ k * (τ * γ) ≤ 2 * A * γ ^ k * (1 / 2) :=
            mul_le_mul_of_nonneg_left hτγ (by positivity)
          nlinarith
        rw [pow_succ τ m]
        nlinarith
      have hc2 : 0 ≤ 2 * A * γ ^ (k + 1) + K * τ ^ m := by positivity
      have hFG : |F (k + 1) G| ≤ (A * γ ^ k + K * τ ^ (m + 1)) * (eLpNorm h pp volume).toReal :=
        e2.trans ((mul_le_mul_of_nonneg_left rG hc2).trans (by nlinarith))
      have hrat : η / (K + c + 1) * (K + c + 1) = η := by field_simp
      rw [hsplit]
      calc |F k (fun z => φ z - h z) + F k h| ≤ |F k (fun z => φ z - h z)| + |F k h| :=
            abs_add_le _ _
        _ ≤ K * (η / (K + c + 1)) + c * (eLpNorm h pp volume).toReal := by
            have h1 := e1.trans (mul_le_mul_of_nonneg_left rd hK)
            have h2 := hFh.trans (add_le_add le_rfl hFG)
            rw [hc]
            nlinarith
        _ ≤ K * (η / (K + c + 1)) + c * (N + η / (K + c + 1)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left rh hc0)
        _ ≤ c * N + η := by
            have : 0 ≤ η / (K + c + 1) := hη'.le
            nlinarith
  intro φ C hφ hfin
  have ht : Tendsto (fun m : ℕ => (2 * A * γ ^ 0 + K * τ ^ m) * (eLpNorm φ pp volume).toReal)
      atTop (𝓝 ((2 * A * γ ^ 0 + K * 0) * (eLpNorm φ pp volume).toReal)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hτ (by linarith)).const_mul K |>.const_add _
      ).mul_const _
  have := ge_of_tendsto' ht (fun m => key m 0 φ C hφ hfin)
  simpa using this
lemma lsc_mul {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hg : LowerSemicontinuous g) (hg0 : ∀ x, 0 ≤ g x) :
    LowerSemicontinuous (fun x => f x * g x) := by
  intro x y hy'
  have hy : y < f x * g x := hy'
  by_cases hy0 : y < 0
  · exact Eventually.of_forall fun x' => hy0.trans_le (mul_nonneg (hf0 x') (hg0 x'))
  push Not at hy0
  have hfx : 0 < f x := by
    rcases (hf0 x).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hy; linarith
  have hgx : 0 < g x := by
    rcases (hg0 x).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hy; linarith
  have h1 : y / f x < g x := by rw [div_lt_iff₀ hfx]; linarith
  set c := (y / f x + g x) / 2 with hc
  have hc1 : y / f x < c := by rw [hc]; linarith
  have hc2 : c < g x := by rw [hc]; linarith
  have hc0 : 0 < c := lt_of_le_of_lt (div_nonneg hy0 hfx.le) hc1
  have h2 : y / c < f x := by
    rw [div_lt_iff₀ hc0]
    have := (div_lt_iff₀ hfx).1 hc1
    linarith
  filter_upwards [hg x c hc2, (hf.tendsto x).eventually_const_lt h2] with x' hgx' hfx'
  have hyc : 0 ≤ y / c := div_nonneg hy0 hc0.le
  calc y = y / c * c := by field_simp
    _ < f x' * g x' := mul_lt_mul'' hfx' hgx' hyc hc0.le
end LevyEK
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyEK
open LevyKS EthierKurtz
variable {d : ℕ}
lemma const_bound {M ε α A cθ c₁ c₂ w L bb : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hα : 0 ≤ α) (hA : 0 ≤ A) (hcθ : 0 ≤ cθ) (hc₁ : 0 ≤ c₁) (hc₁L : c₁ ≤ L) (hc₂ : 0 ≤ c₂)
    (hc₂L : c₂ ≤ L) (hw : 0 < w) (hwL : w⁻¹ ≤ L) (hL : 1 ≤ L)
    (hbb : bb = 2 * α + 2 * M + 1 + 2 * A) :
    (2 * α * c₁ + (M + ε + M / (2 * w)) + 2 * A * c₁) * (ε / (bb * L + 1)) ≤ ε ∧
    1 + 2 * M / w + (α * c₂ + (M + ε + M / (2 * w)) * c₁ + cθ + A * c₂ +
      2 * (2 * α * c₁ + (M + ε + M / (2 * w)) + 2 * A * c₁) / (ε / (bb * L + 1))) ≤
      (1 + 2 * M + α + (2 * M + 1) + cθ + A + 2 * bb * (bb + 1) / ε) * L ^ 2 := by
  have hL0 : 0 ≤ L := by linarith
  have hbb0 : 0 ≤ bb := by rw [hbb]; positivity
  have hMw : M / w ≤ M * L := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hwL hM
  have hβb : M + ε + M / (2 * w) ≤ (2 * M + 1) * L := by
    have e : M / (2 * w) = M / w / 2 := by field_simp
    rw [e]
    have : M ≤ M * L := le_mul_of_one_le_right hM hL
    nlinarith
  have hβb0 : 0 ≤ M + ε + M / (2 * w) := by positivity
  set β' := 2 * α * c₁ + (M + ε + M / (2 * w)) + 2 * A * c₁ with hβ'
  have hβ'0 : 0 ≤ β' := by positivity
  have hβ'L : β' ≤ bb * L := by
    rw [hβ', hbb]
    have h1 : 2 * α * c₁ ≤ 2 * α * L := mul_le_mul_of_nonneg_left hc₁L (by positivity)
    have h2 : 2 * A * c₁ ≤ 2 * A * L := mul_le_mul_of_nonneg_left hc₁L (by positivity)
    nlinarith
  have hden : 0 < bb * L + 1 := by positivity
  constructor
  · rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith
  · have hη : 2 * β' / (ε / (bb * L + 1)) = 2 * β' * (bb * L + 1) / ε := by
      field_simp
    rw [hη]
    have hL2 : L ≤ L ^ 2 := by nlinarith
    have h1 : 2 * β' * (bb * L + 1) / ε ≤ 2 * bb * (bb + 1) / ε * L ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hε]
      have : bb * L + 1 ≤ (bb + 1) * L := by nlinarith
      have h2 : 2 * β' * (bb * L + 1) ≤ 2 * (bb * L) * ((bb + 1) * L) :=
        mul_le_mul (by linarith) this (by positivity) (by positivity)
      nlinarith
    have t1 : 2 * M / w ≤ 2 * M * L ^ 2 := by
      have : 2 * M / w = 2 * (M / w) := by ring
      rw [this]; nlinarith
    have t2 : α * c₂ ≤ α * L ^ 2 := mul_le_mul_of_nonneg_left (hc₂L.trans hL2) hα
    have t3 : (M + ε + M / (2 * w)) * c₁ ≤ (2 * M + 1) * L ^ 2 := by
      calc (M + ε + M / (2 * w)) * c₁ ≤ ((2 * M + 1) * L) * L :=
            mul_le_mul hβb hc₁L hc₁ (by positivity)
        _ = (2 * M + 1) * L ^ 2 := by ring
    have t4 : cθ ≤ cθ * L ^ 2 := le_mul_of_one_le_right hcθ (by nlinarith)
    have t5 : A * c₂ ≤ A * L ^ 2 := mul_le_mul_of_nonneg_left (hc₂L.trans hL2) hA
    have t6 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith
lemma geom_bounds {r s CS : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s ≤ 1) (hCS : 1 ≤ CS) (k : ℕ) :
    CS * Dn r s k ≤ (1 + 2 * CS * (4 * (r + 2 * s + 1) / (r * s) + 1) ^ 2 + 32 / s ^ 2) * 4 ^ k ∧
    2 * CS * Dn r s k ^ 2 ≤
      (1 + 2 * CS * (4 * (r + 2 * s + 1) / (r * s) + 1) ^ 2 + 32 / s ^ 2) * 4 ^ k ∧
    (w0 (rh s k))⁻¹ ≤ (1 + 2 * CS * (4 * (r + 2 * s + 1) / (r * s) + 1) ^ 2 + 32 / s ^ 2) * 4 ^ k ∧
    1 ≤ (1 + 2 * CS * (4 * (r + 2 * s + 1) / (r * s) + 1) ^ 2 + 32 / s ^ 2) * 4 ^ k := by
  set Db := 4 * (r + 2 * s + 1) / (r * s) + 1 with hDb
  have hDb1 : 1 ≤ Db := by rw [hDb]; have : 0 ≤ 4 * (r + 2 * s + 1) / (r * s) := by positivity
                           linarith
  have hDn := Dn_le (r := r) hr hs k
  have hDn0 : 0 ≤ Dn r s k := by unfold Dn; have := wn_pos hr hs k; positivity
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h4k : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have h24 : (2 : ℝ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  set Λ := 1 + 2 * CS * Db ^ 2 + 32 / s ^ 2 with hΛ
  have hs2 : 0 ≤ 32 / s ^ 2 := by positivity
  have hDbsq : Db ≤ Db ^ 2 := by nlinarith
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; nlinarith
  refine ⟨?_, ?_, ?_, by nlinarith⟩
  · calc CS * Dn r s k ≤ CS * (Db * 2 ^ k) := mul_le_mul_of_nonneg_left hDn (by linarith)
      _ ≤ (2 * CS * Db ^ 2) * 4 ^ k := by
          have : Db * 2 ^ k ≤ Db ^ 2 * 4 ^ k := mul_le_mul hDbsq h24 (by positivity) (by positivity)
          nlinarith
      _ ≤ Λ * 4 ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hΛ]; linarith
  · have : Dn r s k ^ 2 ≤ Db ^ 2 * 4 ^ k := by
      rw [h4, ← mul_pow]; exact pow_le_pow_left₀ hDn0 hDn 2
    calc 2 * CS * Dn r s k ^ 2 ≤ 2 * CS * (Db ^ 2 * 4 ^ k) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (2 * CS * Db ^ 2) * 4 ^ k := by ring
      _ ≤ Λ * 4 ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hΛ]; linarith
  · have hρ := rh_pos hs k
    have hρ1 : rh s k ≤ 1 := (rh_le hs k).trans (by linarith)
    have e : (w0 (rh s k))⁻¹ = (rh s k)⁻¹ ^ 2 + 1 := by
      unfold w0; field_simp
    rw [e]
    have hi := rh_inv_sq_le hs k
    have hi1 : 1 ≤ (rh s k)⁻¹ ^ 2 := by
      have : 1 ≤ (rh s k)⁻¹ := one_le_inv₀ hρ |>.2 hρ1
      nlinarith
    calc (rh s k)⁻¹ ^ 2 + 1 ≤ 2 * (16 / s ^ 2 * 4 ^ k) := by linarith
      _ = 32 / s ^ 2 * 4 ^ k := by ring
      _ ≤ Λ * 4 ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hΛ]; nlinarith
end LevyEK
end
section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace LevyEK
open LevyKS EthierKurtz
noncomputable def tbump (t₀ δ : ℝ) (hδ : 0 < δ) : ContDiffBump t₀ :=
  ⟨δ, 2 * δ, hδ, by linarith⟩
lemma pow4_sq (k : ℕ) : ((4 : ℝ) ^ k) ^ 2 = 16 ^ k := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num
noncomputable def alphaC (d : ℕ) (ε : ℝ) : ℝ := (d : ℝ) ^ 2 / 2 * ε + 2 * ε
noncomputable def bbC (d : ℕ) (ε Mp A₀ : ℝ) : ℝ := 2 * alphaC d ε + 2 * Mp + 1 + 2 * A₀
noncomputable def AbC (d : ℕ) (ε Mp A₀ cθ : ℝ) : ℝ :=
  1 + 2 * Mp + alphaC d ε + (2 * Mp + 1) + cθ + A₀ +
    2 * bbC d ε Mp A₀ * (bbC d ε Mp A₀ + 1) / ε
noncomputable def LamC (r s CS : ℝ) : ℝ :=
  1 + 2 * CS * (4 * (r + 2 * s + 1) / (r * s) + 1) ^ 2 + 32 / s ^ 2
lemma alphaC_nonneg (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ alphaC d ε := by unfold alphaC; positivity
lemma bbC_nonneg (d : ℕ) {ε Mp A₀ : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ Mp) (hA : 0 ≤ A₀) :
    0 ≤ bbC d ε Mp A₀ := by unfold bbC; have := alphaC_nonneg d hε; positivity
lemma AbC_nonneg (d : ℕ) {ε Mp A₀ cθ : ℝ} (hε : 0 < ε) (hM : 0 ≤ Mp) (hA : 0 ≤ A₀)
    (hc : 0 ≤ cθ) : 0 ≤ AbC d ε Mp A₀ cθ := by
  unfold AbC; have := alphaC_nonneg d hε.le; have := bbC_nonneg d hε.le hM hA; positivity
lemma LamC_nonneg {r s CS : ℝ} (hr : 0 < r) (hs : 0 < s) (hC : 0 ≤ CS) : 0 ≤ LamC r s CS := by
  unfold LamC; positivity
section
variable {d : ℕ} [NeZero d]
  {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
lemma cell_step {Mp : ℝ} (hcf : CoefHyp a b ν Mp) {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {C₁ C₂ C e : ℝ}
    (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hJA : JAProp d a₀ ((d : ℝ) + 3) C₁ C₂ C e)
    {θ : ℝ → ℝ} {cθ : ℝ} (hθs : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθ0 : ∀ t, 0 ≤ θ t) (hθ1 : ∀ t, θ t ≤ 1) (hcθ : ∀ t, |deriv θ t| ≤ cθ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r s CS : ℝ} (hr : 0 < r) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hCS1 : 1 ≤ CS) (hCS : ∀ i, i ≤ 2 → ∀ y, ‖iteratedFDeriv ℝ i Sprof y‖ ≤ CS)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {ρm : EuclideanSpace ℝ (Fin d) → ℝ} (hρm : Integrable ρm) (hρm0 : ∀ y, 0 ≤ ρm y)
    (hρm1 : ∫ y, ρm y = 1)
    (hloc : ∀ k y, ρm y ≠ 0 → ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), θ t ≠ 0 →
      phi x₀ r s (k + 1) (x + y) = 1 → ‖a (t.toNNReal, x) - a₀‖ ≤ ε ∧
        ∫ y' in Metric.closedBall 0 (rh s k), wt y' ∂(ν (t.toNNReal, x)) ≤ ε)
    (k : ℕ) (h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) :
    ∃ G Bg, BM G Bg ∧ eLpNorm G (ENNReal.ofReal ((d : ℝ) + 3)) volume ≤
        ENNReal.ofReal ((alphaC d ε + ε) * C₂) * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume ∧
      |Ld 1 P X ρm (fun z => psi θ (phi x₀ r s k) z * h z)| ≤
        AbC d ε Mp ((d : ℝ) ^ 2 / 2 * ‖a₀‖) cθ * LamC r s CS ^ 2 * C * 16 ^ k *
          (eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal +
        |Ld 1 P X ρm (fun z => psi θ (phi x₀ r s (k + 1)) z * G z)| := by
  have hMp : 0 ≤ Mp := hcf.M_nonneg
  have hA₀0 : 0 ≤ (d : ℝ) ^ 2 / 2 * ‖a₀‖ := by positivity
  have hcθ0 : 0 ≤ cθ := (abs_nonneg _).trans (hcθ 0)
  have hα0 := alphaC_nonneg d hε0.le
  have hbb0 := bbC_nonneg d hε0.le hMp hA₀0
  have hΛ0 := LamC_nonneg hr hs0 (by linarith : (0 : ℝ) ≤ CS)
  obtain ⟨u, H, B, hpot, hU, -, hHn⟩ := pot_of_JA hC hJA le_rfl hh hhc
  simp only [Real.one_rpow, mul_one] at hU
  have hNh0 : 0 ≤ (eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal :=
    ENNReal.toReal_nonneg
  obtain ⟨Bh, hBh⟩ := hh.continuous.bounded_above_of_compact_support hhc
  have hhBM : BM h Bh := ⟨hh.continuous.measurable, fun z => by
    simpa [Real.norm_eq_abs] using hBh z⟩
  obtain ⟨g1, g2, g3, g4⟩ := geom_bounds hr hs0 hs1 hCS1 k
  have hL0 : 0 ≤ LamC r s CS * 4 ^ k := by positivity
  have hη0 : 0 < ε / (bbC d ε Mp ((d : ℝ) ^ 2 / 2 * ‖a₀‖) * (LamC r s CS * 4 ^ k) + 1) := by
    positivity
  have hη1 : ε / (bbC d ε Mp ((d : ℝ) ^ 2 / 2 * ‖a₀‖) * (LamC r s CS * 4 ^ k) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 0 ≤ bbC d ε Mp ((d : ℝ) ^ 2 / 2 * ‖a₀‖) * (LamC r s CS * 4 ^ k) := by positivity
    linarith
  have hn := nestCut_phi x₀ hr hs0 hCS k
  have hρ1 : rh s k ≤ 1 := (rh_le hs0 k).trans (by linarith)
  have hlev := Ld_level hcf hX hθs hθc hθ0 hθ1 hcθ hn (hasCompactSupport_phi x₀ hr hs0 k)
    hρ1 hpot hhBM hU hε0.le hη0 hη1 hρm hρm0 hρm1 (hloc k) (α := alphaC d ε)
    (βb := Mp + ε + Mp / (2 * w0 (rh s k))) (A := (d : ℝ) ^ 2 / 2 * ‖a₀‖)
    (β' := 2 * alphaC d ε * (CS * Dn r s k) + (Mp + ε + Mp / (2 * w0 (rh s k))) +
      2 * ((d : ℝ) ^ 2 / 2 * ‖a₀‖) * (CS * Dn r s k)) rfl rfl rfl rfl
  have hD0 : 0 ≤ Dn r s k := by unfold Dn; have := wn_pos hr hs0 k; positivity
  obtain ⟨cb1, cb2⟩ := const_bound (M := Mp) (ε := ε) (α := alphaC d ε)
    (A := (d : ℝ) ^ 2 / 2 * ‖a₀‖) (cθ := cθ)
    (c₁ := CS * Dn r s k) (c₂ := 2 * CS * Dn r s k ^ 2) (w := w0 (rh s k))
    (L := LamC r s CS * 4 ^ k) (bb := bbC d ε Mp ((d : ℝ) ^ 2 / 2 * ‖a₀‖))
    hMp hε0 hε1 hα0 hA₀0 hcθ0 (by positivity) g1 (by positivity) g2
    (w0_pos (rh_pos hs0 k)) g3 g4 rfl
  have hw0 := w0_pos (rh_pos hs0 k)
  have hκ0 : 0 ≤ alphaC d ε + (2 * alphaC d ε * (CS * Dn r s k) +
      (Mp + ε + Mp / (2 * w0 (rh s k))) + 2 * ((d : ℝ) ^ 2 / 2 * ‖a₀‖) * (CS * Dn r s k)) *
      (ε / (bbC d ε Mp ((d : ℝ) ^ 2 / 2 * ‖a₀‖) * (LamC r s CS * 4 ^ k) + 1)) := by
    positivity
  have hκε : alphaC d ε + (2 * alphaC d ε * (CS * Dn r s k) +
      (Mp + ε + Mp / (2 * w0 (rh s k))) + 2 * ((d : ℝ) ^ 2 / 2 * ‖a₀‖) * (CS * Dn r s k)) *
      (ε / (bbC d ε Mp ((d : ℝ) ^ 2 / 2 * ‖a₀‖) * (LamC r s CS * 4 ^ k) + 1)) ≤
      alphaC d ε + ε := by linarith
  have e2 : AbC d ε Mp ((d : ℝ) ^ 2 / 2 * ‖a₀‖) cθ = 1 + 2 * Mp + alphaC d ε + (2 * Mp + 1) +
      cθ + (d : ℝ) ^ 2 / 2 * ‖a₀‖ + 2 * bbC d ε Mp ((d : ℝ) ^ 2 / 2 * ‖a₀‖) *
        (bbC d ε Mp ((d : ℝ) ^ 2 / 2 * ‖a₀‖) + 1) / ε := rfl
  have hB₀ : 0 ≤ C * (eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal := by positivity
  have hconst := mul_le_mul_of_nonneg_right cb2 hB₀
  rw [← e2] at hconst
  generalize alphaC d ε + (2 * alphaC d ε * (CS * Dn r s k) +
      (Mp + ε + Mp / (2 * w0 (rh s k))) + 2 * ((d : ℝ) ^ 2 / 2 * ‖a₀‖) * (CS * Dn r s k)) *
      (ε / (bbC d ε Mp ((d : ℝ) ^ 2 / 2 * ‖a₀‖) * (LamC r s CS * 4 ^ k) + 1)) = κ
    at hκ0 hκε hlev
  refine ⟨fun z => κ * H z, κ * B, ⟨measurable_const.mul hpot.Hmeas, fun z => ?_⟩, ?_, ?_⟩
  · rw [abs_of_nonneg (mul_nonneg hκ0 (hpot.Hnn z))]
    exact mul_le_mul_of_nonneg_left (hpot.Hle z) hκ0
  · have e : (fun z => κ * H z) = κ • H := rfl
    rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal hκ0]
    calc ENNReal.ofReal κ * eLpNorm H (ENNReal.ofReal ((d : ℝ) + 3)) volume ≤
          ENNReal.ofReal κ * (ENNReal.ofReal C₂ *
            eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume) := by gcongr
      _ = ENNReal.ofReal (κ * C₂) * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hκ0]
      _ ≤ ENNReal.ofReal ((alphaC d ε + ε) * C₂) *
            eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume := by
          gcongr
  · refine hlev.trans ?_
    refine add_le_add ?_ (le_abs_self _)
    refine hconst.trans (le_of_eq ?_)
    rw [mul_pow, pow4_sq]; ring
end
theorem cell_main (d : ℕ) [NeZero d]
    (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 < c)
    (hsym₀ : ∀ u v, inner ℝ (a₀ u) v = inner ℝ u (a₀ v))
    (hell₀ : ∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ u (a₀ u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M r δ ρ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)),
      0 < r → 0 < δ → 0 < ρ → 0 ≤ t₀ → ∃ N : ℝ, 0 ≤ N ∧
      ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))),
        Measurable a → Measurable b → (∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) →
        (∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z)) →
        (∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
          Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z))) →
        (∀ z, ∫ y, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) ≤ M) →
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), |(t : ℝ) - t₀| ≤ 2 * δ →
          dist x x₀ ≤ 4 * r → ‖a (t, x) - a₀‖ ≤ ε ∧
            ∫ y in Metric.closedBall 0 ρ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν (t, x)) ≤ ε) →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) (Ω : Type) [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          SolvesLevyTypeMartingaleProblem a b ν μ P X →
          ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
            ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) *
              (Set.Icc (t₀ - δ) (t₀ + δ) ×ˢ Metric.closedBall x₀ r).indicator g
                (t, X t.toNNReal w))) ∂P ≤
              ENNReal.ofReal N * eLpNorm ((Set.Icc (t₀ - δ) (t₀ + δ) ×ˢ
                Metric.closedBall x₀ r).indicator g) (ENNReal.ofReal ((d : ℝ) + 3)) volume := by
  obtain ⟨C₁, C₂, hC₁, hC₂, C, e, hC, he, hJA⟩ :=
    EthierKurtz.levy_potential_estimates_explicit d a₀ c hc hsym₀ hell₀
  have hJA' : JAProp d a₀ ((d : ℝ) + 3) C₁ C₂ C e := hJA
  have hκc : 0 < (d : ℝ) ^ 2 / 2 + 3 := by positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (32 * (C₂ + 1) * ((d : ℝ) ^ 2 / 2 + 3)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  refine ⟨ε, hε0, ?_⟩
  intro M r δ ρb t₀ x₀ hr hδ hρb ht₀
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]
    have : (3 : ℝ) ≤ (d : ℝ) ^ 2 / 2 + 3 := by have := sq_nonneg (d : ℝ); linarith
    nlinarith
  have hτγ : (alphaC d ε + ε) * C₂ * 16 ≤ 1 / 2 := by
    have e1 : alphaC d ε + ε = 1 / (32 * (C₂ + 1)) := by
      unfold alphaC; rw [hεdef]; field_simp; ring
    rw [e1]
    rw [show 1 / (32 * (C₂ + 1)) * C₂ * 16 = C₂ / (2 * (C₂ + 1)) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min r (min ρb 1) := ⟨_, rfl⟩
  have hs0 : 0 < s := hsdef ▸ lt_min hr (lt_min hρb one_pos)
  have hsr : s ≤ r := hsdef ▸ min_le_left _ _
  have hsρ : s ≤ ρb := hsdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hs1 : s ≤ 1 := hsdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨CS, hCS1, hCS⟩ := Sprof_bound
  obtain ⟨bump, hbump⟩ : ∃ bump : ContDiffBump t₀, bump = tbump t₀ δ hδ := ⟨_, rfl⟩
  have hrI : bump.rIn = δ := by rw [hbump]; rfl
  have hrO : bump.rOut = 2 * δ := by rw [hbump]; rfl
  have hθs : ContDiff ℝ ∞ (⇑bump) := bump.contDiff
  have hθc : HasCompactSupport (⇑bump) := bump.hasCompactSupport
  have hθ0 : ∀ t, 0 ≤ bump t := fun t => bump.nonneg
  have hθ1 : ∀ t, bump t ≤ 1 := fun t => bump.le_one
  obtain ⟨cθ', hcθ'⟩ := (hθs.continuous_deriv (by simp)).bounded_above_of_compact_support
    hθc.deriv
  have hcθ0 : 0 ≤ max cθ' 0 := le_max_right _ _
  have hcθ : ∀ t, |deriv (⇑bump) t| ≤ max cθ' 0 := fun t => by
    rw [← Real.norm_eq_abs]; exact (hcθ' t).trans (le_max_left _ _)
  have hMp : 0 ≤ max M 0 := le_max_right _ _
  have hA₀0 : 0 ≤ (d : ℝ) ^ 2 / 2 * ‖a₀‖ := by positivity
  have hAi0 : 0 ≤ AbC d ε (max M 0) ((d : ℝ) ^ 2 / 2 * ‖a₀‖) (max cθ' 0) * LamC r s CS ^ 2 * C := by
    have := AbC_nonneg d hε0 hMp hA₀0 hcθ0
    positivity
  refine ⟨2 * (AbC d ε (max M 0) ((d : ℝ) ^ 2 / 2 * ‖a₀‖) (max cθ' 0) * LamC r s CS ^ 2 * C),
    by positivity, ?_⟩
  generalize hAi : AbC d ε (max M 0) ((d : ℝ) ^ 2 / 2 * ‖a₀‖) (max cθ' 0) * LamC r s CS ^ 2 * C
    = Ai at hAi0
  intro a b ν ha hb hab hfin hmeas hbdd hloc μ Ω _ P _ X hX g hg hg01
  have hcf : CoefHyp a b ν (max M 0) :=
    ⟨ha, hb, fun z => ⟨(hab z).1.trans (le_max_left _ _), (hab z).2.trans (le_max_left _ _)⟩,
      ⟨hfin, hmeas, ⟨M, hbdd⟩⟩, fun z => (hbdd z).trans (le_max_left _ _)⟩
  have hXm := hX.1
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hr
  have hp : (1 : ℝ) < (d : ℝ) + 3 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  have hψ01 : ∀ k z, 0 ≤ psi (⇑bump) (phi x₀ r s k) z ∧ psi (⇑bump) (phi x₀ r s k) z ≤ 1 :=
    fun k => abs_psi_le hθ0 hθ1 (fun x => cutS_nonneg _ _ _ _) (fun x => cutS_le_one _ _ _ _)
  have hψcont : ∀ k, Continuous (psi (⇑bump) (phi x₀ r s k)) := fun k =>
    (contDiff_psi hθs (contDiff_cutS _ _ _)).continuous
  have hBMψ : ∀ k (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (C' : ℝ), BM φ C' →
      BM (fun z => psi (⇑bump) (phi x₀ r s k) z * φ z) C' := by
    intro k φ C' hφ
    exact BM_psi_mul hθs.continuous (contDiff_cutS _ _ _).continuous hθ0 hθ1
      (fun x => cutS_nonneg _ _ _ _) (fun x => cutS_le_one _ _ _ _) hφ
  have hlocal : ∀ n k y, moll (d := d) (n + n₀) y ≠ 0 → ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      bump t ≠ 0 → phi x₀ r s (k + 1) (x + y) = 1 →
      ‖a (t.toNNReal, x) - a₀‖ ≤ ε ∧
        ∫ y' in Metric.closedBall 0 (rh s k), wt y' ∂(ν (t.toNNReal, x)) ≤ ε := by
    intro n k y hy t x hθt hφ
    have hy' : ‖y‖ < r := by
      by_contra hcon
      push Not at hcon
      apply hy
      apply moll_support
      have h1 : (((n + n₀ : ℕ) : ℝ) + 1)⁻¹ ≤ ((n₀ : ℝ) + 1)⁻¹ := by
        apply inv_anti₀ (by positivity); push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [one_div] at hn₀
      linarith
    have ht : |((t.toNNReal : ℝ≥0) : ℝ) - t₀| ≤ 2 * δ := by
      have hmem : t ∈ Function.support (⇑bump) := hθt
      rw [bump.support_eq, Metric.mem_ball, Real.dist_eq, hrO] at hmem
      rcases le_or_gt 0 t with h0 | h0
      · rw [Real.coe_toNNReal _ h0]; exact hmem.le
      · rw [Real.toNNReal_of_nonpos h0.le, NNReal.coe_zero, zero_sub, abs_neg,
          abs_of_nonneg ht₀]
        have := (abs_lt.1 hmem).1
        linarith
    have hx : dist x x₀ ≤ 4 * r := by
      have h1 := phi_ne_norm x₀ hr hs0 (k := k + 1) (x := x + y) (by rw [hφ]; norm_num)
      have h2 := Rn_le (r := r) hs0 (k + 1)
      have h3 := rh_le hs0 (k + 1)
      rw [dist_eq_norm]
      have : ‖x - x₀‖ ≤ ‖x + y - x₀‖ + ‖y‖ := by
        calc ‖x - x₀‖ = ‖(x + y - x₀) - y‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
    obtain ⟨h1, h2⟩ := hloc t.toNNReal x ht hx
    refine ⟨h1, le_trans ?_ h2⟩
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (rh s k) ⊆
        Metric.closedBall 0 ρb :=
      Metric.closedBall_subset_closedBall ((rh_le hs0 k).trans (by linarith))
    exact setIntegral_mono_set (hfin _).integrableOn (ae_of_all _ fun y => wt_nonneg y)
      hsub.eventuallyLE
  have hiter : ∀ n (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) C', BM φ C' →
      eLpNorm φ (ENNReal.ofReal ((d : ℝ) + 3)) volume ≠ ⊤ →
      |Ld 1 P X (moll (n + n₀)) (fun z => psi (⇑bump) (phi x₀ r s 0) z * φ z)| ≤
        2 * Ai * (eLpNorm φ (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal := by
    intro n
    obtain ⟨K, hK0, hK⟩ := Ld_bound_real (P := P) hp one_pos hXm (n + n₀)
    refine nested_iter (p := (d : ℝ) + 3) hp.le
      (fun k φ => Ld 1 P X (moll (n + n₀)) (fun z => psi (⇑bump) (phi x₀ r s k) z * φ z))
      ?_ (A := Ai) (γ := 16) (τ := (alphaC d ε + ε) * C₂) (K := K) hAi0 (by norm_num)
      (by have := alphaC_nonneg d hε0.le; positivity) (by linarith) hK0 ?_ ?_
    · intro k φ ψ C' D hφ hψ
      have e : (fun z => psi (⇑bump) (phi x₀ r s k) z * (φ z - ψ z)) =
          fun z => psi (⇑bump) (phi x₀ r s k) z * φ z - psi (⇑bump) (phi x₀ r s k) z * ψ z := by
        funext z; ring
      show Ld 1 P X (moll (n + n₀)) (fun z => psi (⇑bump) (phi x₀ r s k) z * (φ z - ψ z)) = _
      rw [e]
      exact Ld_sub one_pos hXm (moll_integrable _) (hBMψ k φ C' hφ) (hBMψ k ψ D hψ)
    · intro k φ C' hφ hfinφ
      have hle : eLpNorm (fun z => psi (⇑bump) (phi x₀ r s k) z * φ z)
          (ENNReal.ofReal ((d : ℝ) + 3)) volume ≤ eLpNorm φ (ENNReal.ofReal ((d : ℝ) + 3)) volume := by
        refine eLpNorm_mono fun z => ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ01 k z).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hψ01 k z).2
      have hfin2 := ne_top_of_le_ne_top hfinφ hle
      exact (hK _ _ (hBMψ k φ C' hφ) hfin2).trans
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfinφ hle) hK0)
    · intro k h hh hhc
      have := cell_step hcf hX hC hC₂ hJA' hθs hθc hθ0 hθ1 hcθ hr hs0 hs1 hCS1 hCS hε0 hε1
        (moll_integrable (n + n₀)) (moll_nonneg _) (moll_integral _) (hlocal n) k h hh hhc
      rw [← hAi]
      exact this
  set V := Set.Icc (t₀ - δ) (t₀ + δ) ×ˢ Metric.closedBall x₀ r with hV
  have hVm : MeasurableSet V := measurableSet_Icc.prod measurableSet_closedBall
  set gt := V.indicator g with hgtdef
  have hgt0 : ∀ z, 0 ≤ gt z := fun z => by
    rw [hgtdef]; by_cases hz : z ∈ V
    · rw [Set.indicator_of_mem hz]; exact (hg01 z).1
    · rw [Set.indicator_of_notMem hz]
  have hgt1 : ∀ z, gt z ≤ 1 := fun z => by
    rw [hgtdef]; by_cases hz : z ∈ V
    · rw [Set.indicator_of_mem hz]; exact (hg01 z).2
    · rw [Set.indicator_of_notMem hz]; norm_num
  have hgt : BM gt 1 := ⟨hg.indicator hVm, fun z => by
    rw [abs_of_nonneg (hgt0 z)]; exact hgt1 z⟩
  have hgtfin : eLpNorm gt (ENNReal.ofReal ((d : ℝ) + 3)) volume ≠ ⊤ := by
    have hle : eLpNorm gt (ENNReal.ofReal ((d : ℝ) + 3)) volume ≤ eLpNorm (V.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal ((d : ℝ) + 3)) volume := by
      refine eLpNorm_mono fun z => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hgt0 z)]
      by_cases hz : z ∈ V
      · rw [Set.indicator_of_mem hz, abs_one]; exact hgt1 z
      · rw [hgtdef, Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, abs_zero]
    refine ne_top_of_le_ne_top ?_ (hle.trans (eLpNorm_indicator_const_le (1 : ℝ) _))
    have hVf : volume V ≠ ⊤ :=
      ((isCompact_Icc.prod (isCompact_closedBall x₀ r)).measure_lt_top).ne
    exact ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hVf)
  have hLam : Lam 1 P X gt ≤ 2 * Ai * (eLpNorm gt (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hη' : 0 < η / (2 * Ai + 1) := by positivity
    obtain ⟨ψ, hψlsc, hψBM, hψ0, hgψ, hψn⟩ := exists_lsc_above hp.le hgt hη'
    have hψfin : eLpNorm ψ (ENNReal.ofReal ((d : ℝ) + 3)) volume ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hgtfin, ENNReal.ofReal_ne_top⟩) hψn
    have hψr : (eLpNorm ψ (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal ≤ (eLpNorm gt (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal + η / (2 * Ai + 1) := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hgtfin, ENNReal.ofReal_ne_top⟩) hψn
      rwa [ENNReal.toReal_add hgtfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη'.le] at this
    set Ψ := fun z => psi (⇑bump) (phi x₀ r s 0) z * ψ z with hΨ
    have hΨlsc : LowerSemicontinuous Ψ := lsc_mul (hψcont 0) (fun z => (hψ01 0 z).1) hψlsc hψ0
    have hΨBM : BM Ψ 1 := hBMψ 0 ψ 1 hψBM
    have hΨ0 : ∀ z, 0 ≤ Ψ z := fun z => mul_nonneg (hψ01 0 z).1 (hψ0 z)
    have hLΨ : Lam 1 P X Ψ ≤ 2 * Ai * (eLpNorm ψ (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal :=
      Lam_le_of_Ld one_pos hXm hΨlsc hΨBM hΨ0 (fun n => moll_integrable (n + n₀))
        (fun n => moll_nonneg (n + n₀)) (fun n => moll_integral (n + n₀))
        (fun n y hy => moll_support (n + n₀) y (le_trans (by
          apply inv_anti₀ (by positivity); push_cast; linarith [Nat.cast_nonneg (α := ℝ) n₀]) hy))
        (fun n => (le_abs_self _).trans (hiter n ψ 1 hψBM hψfin))
    have hmono : Lam 1 P X gt ≤ Lam 1 P X Ψ := by
      refine Lam_mono one_pos hXm hgt hΨBM (fun z => ?_)
      by_cases hz : z ∈ V
      · have h1 : psi (⇑bump) (phi x₀ r s 0) z = 1 := by
          obtain ⟨hzt, hzx⟩ := hz
          show bump z.1 * phi x₀ r s 0 z.2 = 1
          rw [phi_zero_eq_one x₀ hr hs0 (by rw [← dist_eq_norm]; exact hzx)]
          rw [bump.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hrI]
            constructor <;> linarith [hzt.1, hzt.2])]
          norm_num
        show gt z ≤ psi (⇑bump) (phi x₀ r s 0) z * ψ z
        rw [h1, one_mul]
        exact (le_abs_self _).trans (hgψ z)
      · show gt z ≤ psi (⇑bump) (phi x₀ r s 0) z * ψ z
        rw [hgtdef, Set.indicator_of_notMem hz]
        exact hΨ0 z
    have hN0 : 0 ≤ (eLpNorm gt (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal := ENNReal.toReal_nonneg
    calc Lam 1 P X gt ≤ 2 * Ai * ((eLpNorm gt (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal + η / (2 * Ai + 1)) :=
          hmono.trans (hLΨ.trans (mul_le_mul_of_nonneg_left hψr (by positivity)))
      _ ≤ 2 * Ai * (eLpNorm gt (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal + η := by
          have : 2 * Ai * (η / (2 * Ai + 1)) ≤ η := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          nlinarith
  have hLE := Lam_eq_LamE (P := P) one_pos hXm hgt hgt0
  have hLEfin : LamE 1 P X gt ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (LamE_le one_pos hgt)
  have hgoal : ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) *
      gt (t, X t.toNNReal w))) ∂P = LamE 1 P X gt := by
    unfold LamE; simp only [one_mul]
  rw [hgoal, ← ENNReal.ofReal_toReal hLEfin, ← hLE]
  calc ENNReal.ofReal (Lam 1 P X gt) ≤ ENNReal.ofReal (2 * Ai * (eLpNorm gt (ENNReal.ofReal ((d : ℝ) + 3)) volume).toReal) :=
        ENNReal.ofReal_le_ofReal hLam
    _ = ENNReal.ofReal (2 * Ai) * eLpNorm gt (ENNReal.ofReal ((d : ℝ) + 3)) volume := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hgtfin]
end LevyEK
end

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal

theorem solution (d : ℕ) [NeZero d]
    (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 < c)
    (hsym₀ : ∀ u v, inner ℝ (a₀ u) v = inner ℝ u (a₀ v))
    (hell₀ : ∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ u (a₀ u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M r δ ρ t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)),
      0 < r → 0 < δ → 0 < ρ → 0 ≤ t₀ → ∃ N : ℝ, 0 ≤ N ∧
      ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))),
        Measurable a → Measurable b → (∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) →
        (∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z)) →
        (∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
          Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z))) →
        (∀ z, ∫ y, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) ≤ M) →
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), |(t : ℝ) - t₀| ≤ 2 * δ →
          dist x x₀ ≤ 4 * r → ‖a (t, x) - a₀‖ ≤ ε ∧
            ∫ y in Metric.closedBall 0 ρ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν (t, x)) ≤ ε) →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) (Ω : Type) [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X →
          ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
            ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) *
              (Set.Icc (t₀ - δ) (t₀ + δ) ×ˢ Metric.closedBall x₀ r).indicator g
                (t, X t.toNNReal w))) ∂P ≤
              ENNReal.ofReal N * eLpNorm ((Set.Icc (t₀ - δ) (t₀ + δ) ×ˢ
                Metric.closedBall x₀ r).indicator g) (ENNReal.ofReal ((d : ℝ) + 3)) volume :=
  LevyEK.cell_main d a₀ c hc hsym₀ hell₀
