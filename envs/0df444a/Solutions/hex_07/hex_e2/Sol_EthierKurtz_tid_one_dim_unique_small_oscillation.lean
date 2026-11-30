-- Prove2me | solution 1 for EthierKurtz.tid_one_dim_unique_small_oscillation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:23:34.724849+00:00
-- url     : https://prove2.me/submissions/a95bfdda-54c1-475e-afac-264fa9e3dff6

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion
import Theorems.hex_d4.hex_0f.Thm_EthierKurtz_gaussian_potential_estimates
import Mathlib


-- ===== C1Calc =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ}

/-- The carré du champ `Σ_{ij} a_ij ∂_i f ∂_j f` in coordinates. -/
noncomputable def carre
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (a x (EuclideanSpace.single j 1)) i *
    (fderiv ℝ f x (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single j 1))

lemma deriv_contDiff_one {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (deriv ψ) :=
  (contDiff_succ_iff_deriv.mp hψ).2.2

lemma fderiv_comp_apply {ψ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Differentiable ℝ ψ) (hf : Differentiable ℝ f) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => ψ (f z)) y v = deriv ψ (f y) * fderiv ℝ f y v := by
  have : (fun z => ψ (f z)) = ψ ∘ f := rfl
  rw [this, fderiv_comp y (hψ (f y)) (hf y)]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  exact fderiv_eq_deriv_mul

lemma sum_identity {n : ℕ} (A P Q R S : Fin n → Fin n → ℝ) (p1 p2 c : ℝ)
    (hP : ∀ i j, P i j = p2 * S i j) (hQ : ∀ i j, Q i j = p1 * R i j) :
    (1 / 2) * (∑ i, ∑ j, A i j * (P i j + Q i j)) + p1 * c =
      p1 * ((1 / 2) * (∑ i, ∑ j, A i j * R i j) + c) +
        (1 / 2) * p2 * ∑ i, ∑ j, A i j * S i j := by
  have e1 : ∑ i, ∑ j, A i j * (P i j + Q i j) =
      p2 * (∑ i, ∑ j, A i j * S i j) + p1 * ∑ i, ∑ j, A i j * R i j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hP, hQ]; ring
  rw [e1]; ring

/-- Chain rule for the diffusion operator. -/
lemma diffusionOperator_comp
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionOperator a b (fun z => ψ (f z)) x =
      deriv ψ (f x) * diffusionOperator a b f x +
        (1 / 2) * deriv (deriv ψ) (f x) * carre a f x := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdψ : Differentiable ℝ (deriv ψ) := (deriv_contDiff_one hψ).differentiable one_ne_zero
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hDfd : ∀ v, Differentiable ℝ (fun y => fderiv ℝ f y v) := fun v =>
    fun y => (hDf.differentiable one_ne_zero y).clm_apply (differentiableAt_const v)
  -- first derivative in direction `e_j`
  have h1 : ∀ v, (fun y => fderiv ℝ (fun z => ψ (f z)) y v) =
      fun y => deriv ψ (f y) * fderiv ℝ f y v := by
    intro v; funext y; exact fderiv_comp_apply hψd hfd y v
  -- second derivative
  have h2 : ∀ v w, fderiv ℝ (fun y => deriv ψ (f y) * fderiv ℝ f y v) x w =
      deriv (deriv ψ) (f x) * fderiv ℝ f x w * fderiv ℝ f x v +
        deriv ψ (f x) * fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
    intro v w
    have hA : DifferentiableAt ℝ (fun y => deriv ψ (f y)) x := (hdψ (f x)).comp x (hfd x)
    rw [fderiv_fun_mul hA (hDfd v x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [fderiv_comp_apply hdψ hfd x w]
    ring
  unfold diffusionOperator
  simp only [h1, h2]
  rw [fderiv_comp_apply hψd hfd x (b x)]
  unfold carre
  exact sum_identity (fun i j => (a x (EuclideanSpace.single j 1)) i)
    (fun i j => deriv (deriv ψ) (f x) * fderiv ℝ f x (EuclideanSpace.single i 1) *
      fderiv ℝ f x (EuclideanSpace.single j 1))
    (fun i j => deriv ψ (f x) *
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1))
    (fun i j => fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1))
    (fun i j => fderiv ℝ f x (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single j 1))
    (deriv ψ (f x)) (deriv (deriv ψ) (f x)) (fderiv ℝ f x (b x))
    (fun i j => by ring) (fun i j => rfl)


lemma coord_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |(L (EuclideanSpace.single j 1)) i| ≤ ‖L‖ := by
  have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j 1)) i
  have h2 := L.le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h1.trans h2

lemma fderiv_apply_smooth {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Uniform bounds for `G_u f` and `Γ_u f` over a bounded time interval. -/
lemma exists_gen_bound
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ≥0, u ≤ T → ∀ x,
      |diffusionOperator (fun y => a (u, y)) (fun y => b (u, y)) f x| ≤ M ∧
      |carre (fun y => a (u, y)) f x| ≤ M := by
  obtain ⟨Mab, hMab⟩ := hlocal (Set.Icc 0 T ×ˢ tsupport f) (isCompact_Icc.prod hfc)
  obtain ⟨B1, hB1⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  have hB2 : ∀ j : Fin d, ∃ B, ∀ y,
      ‖fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) y‖ ≤ B := fun j =>
    ((hfc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)).fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      ((fderiv_apply_smooth hf _).continuous_fderiv (by simp))
  choose B2 hB2 using hB2
  set A := max Mab 0
  set M := (1 / 2) * (∑ _i : Fin d, ∑ j : Fin d, A * max (B2 j) 0) + max B1 0 * A +
    ∑ _i : Fin d, ∑ _j : Fin d, A * (max B1 0 * max B1 0) with hM
  have hA : 0 ≤ A := le_max_right _ _
  have hM0 : 0 ≤ M := by
    have : ∀ j : Fin d, 0 ≤ max (B2 j) 0 := fun j => le_max_right _ _
    positivity
  refine ⟨M, hM0, fun u hu x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have hab := hMab (u, x) ⟨⟨zero_le, hu⟩, hx⟩
    have ha : ‖a (u, x)‖ ≤ A := hab.1.trans (le_max_left _ _)
    have hb : ‖b (u, x)‖ ≤ A := hab.2.trans (le_max_left _ _)
    have hcoord : ∀ i j, |(a (u, x) (EuclideanSpace.single j 1)) i| ≤ A :=
      fun i j => (coord_le _ i j).trans ha
    have hD1 : ∀ v, |fderiv ℝ f x v| ≤ max B1 0 * ‖v‖ := fun v => by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ f x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((hB1 x).trans (le_max_left _ _)) (norm_nonneg _))
    have hD1' : ∀ i : Fin d, |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ max B1 0 := by
      intro i; have := hD1 (EuclideanSpace.single i 1)
      rwa [PiLp.norm_single, norm_one, mul_one] at this
    have hD2 : ∀ i j : Fin d, |fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1)| ≤ max (B2 j) 0 := by
      intro i j
      rw [← Real.norm_eq_abs]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      rw [PiLp.norm_single, norm_one, mul_one]
      exact (hB2 j x).trans (le_max_left _ _)
    constructor
    · unfold diffusionOperator
      refine (abs_add_le _ _).trans ?_
      rw [hM, add_assoc]
      refine add_le_add ?_ (le_add_of_le_of_nonneg ?_ (by positivity))
      · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hcoord i j) (hD2 i j) (abs_nonneg _) hA
      · refine (hD1 _).trans ?_
        exact mul_le_mul_of_nonneg_left hb (le_max_right _ _)
    · unfold carre
      have : ∑ _i : Fin d, ∑ _j : Fin d, A * (max B1 0 * max B1 0) ≤ M := by
        rw [hM]
        have : ∀ j : Fin d, 0 ≤ max (B2 j) 0 := fun j => le_max_right _ _
        have : 0 ≤ max B1 0 := le_max_right _ _
        have : 0 ≤ (1 / 2) * (∑ _i : Fin d, ∑ j : Fin d, A * max (B2 j) 0) + max B1 0 * A := by
          positivity
        linarith
      refine le_trans ?_ this
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hcoord i j) (mul_le_mul (hD1' i) (hD1' j) (abs_nonneg _)
        (le_max_right _ _)) (by positivity) hA
  · have h0 : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hx
    have h0' : ∀ j : Fin d, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x = 0 :=
      fun j => fderiv_of_notMem_tsupport ℝ
        (fun h => hx (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1) h))
    unfold diffusionOperator carre
    simp only [h0, h0', ContinuousLinearMap.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, abs_zero, and_self]
    exact hM0


lemma measurable_gen
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      diffusionOperator (fun y => a (z.1, y)) (fun y => b (z.1, y)) f z.2) ∧
    Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => carre (fun y => a (z.1, y)) f z.2) := by
  have hcoord : ∀ i j : Fin d, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      (a z (EuclideanSpace.single j 1)) i) := by
    intro i j
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    exact hc.measurable.comp ha
  have hD1 : ∀ v, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fderiv ℝ f z.2 v) :=
    fun v => ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
      measurable_snd
  have hD2 : ∀ v w, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun y => fderiv ℝ f y v) z.2 w) :=
    fun v w => (((fderiv_apply_smooth hf v).continuous_fderiv (by simp)).clm_apply
      continuous_const).measurable.comp measurable_snd
  have hDb : Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fderiv ℝ f z.2 (b z)) := by
    have hc : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) =>
        p.1 p.2) := by fun_prop
    exact hc.measurable.comp
      (((hf.continuous_fderiv (by simp)).measurable.comp measurable_snd).prodMk hb)
  constructor
  · unfold diffusionOperator
    refine (measurable_const.mul ?_).add hDb
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact (hcoord i j).mul (hD2 _ _)
  · unfold carre
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact (hcoord i j).mul ((hD1 _).mul (hD1 _))

end EthierKurtz.C1


-- ===== C1Ident =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Path integral of a space-time function along `X` over `[s,t]`. -/
noncomputable def PI (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) (w : Ω) : ℝ :=
  ∫ u in (s : ℝ)..(t : ℝ), φ (u.toNNReal, X u.toNNReal w)

lemma measurable_path {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × Ω => φ (p.1.toNNReal, X p.1.toNNReal p.2)) := by
  have h1 : Measurable (fun p : ℝ × Ω => (p.1.toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  exact hφ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk (hXm.comp h1))

lemma measurable_PI {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) (s t : ℝ≥0) :
    Measurable (PI φ X s t) := by
  have hm := measurable_path hXm hφ
  have hsm : StronglyMeasurable (Function.uncurry
      (fun (u : ℝ) (w : Ω) => φ (u.toNNReal, X u.toNNReal w))) := hm.stronglyMeasurable
  unfold PI
  simp only [intervalIntegral]
  exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (s : ℝ) t))).measurable).sub
    ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (t : ℝ) s))).measurable)

lemma abs_PI_le (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {T : ℝ≥0} {M : ℝ}
    (hb : ∀ u : ℝ≥0, u ≤ T → ∀ x, |φ (u, x)| ≤ M) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (w : Ω) : |PI φ X s t w| ≤ M * (t - s) := by
  unfold PI
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
    (C := M) (f := fun u : ℝ => φ (u.toNNReal, X u.toNNReal w)) (fun u hu => by
      rw [Set.uIoc_of_le (by exact_mod_cast hst)] at hu
      rw [Real.norm_eq_abs]
      apply hb
      have : u ≤ (T : ℝ) := le_trans hu.2 (by exact_mod_cast htT)
      exact Real.toNNReal_le_iff_le_coe.mpr this)
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))] at h
  exact h

/-- The generator as a space-time function. -/
noncomputable def Gf
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffusionOperator (fun y => a (z.1, y)) (fun y => b (z.1, y)) f z.2

/-- The carré du champ as a space-time function. -/
noncomputable def Cf
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  carre (fun y => a (z.1, y)) f z.2

lemma PI_Gf_eq
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (s t : ℝ≥0) (w : Ω) :
    PI (Gf a b f) X s t w = ∫ u in (s : ℝ)..(t : ℝ),
      diffusionOperator (fun x => a (u.toNNReal, x)) (fun x => b (u.toNNReal, x)) f
        (X u.toNNReal w) := rfl

/-- The martingale identity with one extra history factor at time `s`. -/
lemma mart_one
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (f (X t w) - f (X s w) - PI (Gf a b f) X s t w) * g (X s w) ∂P = 0 := by
  have := hX.2.2 f hf hfc s t hst 1 (fun _ => s) (fun _ => le_rfl) (fun _ => g)
  simpa [PI_Gf_eq] using this


lemma measurable_eval' {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (τ : ℝ≥0) : Measurable (X τ) := by
  have : X τ = (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun w => (τ, w)) := rfl
  rw [this]; exact hX.comp (measurable_const.prodMk measurable_id)

/-- Split form of the martingale identity, with one history factor at time `s`. -/
lemma mart_split
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    {s t : ℝ≥0} (hst : s ≤ t) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (F (X t w) - F (X s w)) * g (X s w) ∂P =
      ∫ w, PI (Gf a b F) X s t w * g (X s w) ∂P := by
  have h0 := mart_one a b μ P X hX hF hFc hst g
  obtain ⟨M, -, hM⟩ := exists_gen_bound a b hlocal hF hFc t
  have hXs := measurable_eval' hX.1 s
  have hXt := measurable_eval' hX.1 t
  have hFb : ∃ B, ∀ x, |F x| ≤ B := by
    obtain ⟨B, hB⟩ := hFc.exists_bound_of_continuous hF.continuous
    exact ⟨B, fun x => (Real.norm_eq_abs _) ▸ hB x⟩
  obtain ⟨B, hB⟩ := hFb
  have hgm : Measurable (fun w => g (X s w)) := g.continuous.measurable.comp hXs
  have hPI : Measurable (PI (Gf a b F) X s t) :=
    measurable_PI hX.1 (measurable_gen a b ha hb hF).1 s t
  have i1 : Integrable (fun w => (F (X t w) - F (X s w)) * g (X s w)) P := by
    refine Integrable.of_bound (C := (B + B) * ‖g‖) ?_ (ae_of_all _ fun w => ?_)
    · exact (((hF.continuous.measurable.comp hXt).sub (hF.continuous.measurable.comp hXs)).mul
        hgm).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hB _) (hB _))) (g.norm_coe_le_norm _)
        (norm_nonneg _) (by linarith [le_trans (abs_nonneg _) (hB (X t w))])
  have i2 : Integrable (fun w => PI (Gf a b F) X s t w * g (X s w)) P := by
    refine Integrable.of_bound (C := (M * (t - s)) * ‖g‖) ?_ (ae_of_all _ fun w => ?_)
    · exact (hPI.mul hgm).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (abs_PI_le (Gf a b F) X (fun u hu x => (hM u hu x).1) hst le_rfl w)
        (g.norm_coe_le_norm _) (norm_nonneg _) (le_trans (abs_nonneg _)
          (abs_PI_le (Gf a b F) X (fun u hu x => (hM u hu x).1) hst le_rfl w))
  have : ∫ w, (F (X t w) - F (X s w) - PI (Gf a b F) X s t w) * g (X s w) ∂P =
      ∫ w, (F (X t w) - F (X s w)) * g (X s w) ∂P -
        ∫ w, PI (Gf a b F) X s t w * g (X s w) ∂P := by
    rw [← integral_sub i1 i2]; congr 1; funext w; ring
  linarith

lemma hasCompactSupport_pow {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfc : HasCompactSupport f)
    {m : ℕ} (hm : 1 ≤ m) : HasCompactSupport (fun x => f x ^ m) := by
  apply hfc.mono'
  intro x hx
  apply subset_tsupport
  intro h0
  apply hx
  show f x ^ m = 0
  rw [h0]
  exact zero_pow (by omega)

lemma deriv_pow_fun (m : ℕ) : deriv (fun v : ℝ => v ^ m) = fun v => (m : ℝ) * v ^ (m - 1) := by
  funext v; exact (hasDerivAt_pow m v).deriv

lemma deriv_deriv_pow_fun (m : ℕ) :
    deriv (deriv (fun v : ℝ => v ^ m)) = fun v => (m : ℝ) * ((m - 1 : ℕ) * v ^ (m - 1 - 1)) := by
  rw [deriv_pow_fun]
  funext v; exact ((hasDerivAt_pow (m - 1) v).const_mul (m : ℝ)).deriv

lemma Gf_pow
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    Gf a b (fun x => f x ^ m) z =
      (m : ℝ) * f z.2 ^ (m - 1) * Gf a b f z +
        (1 / 2) * ((m : ℝ) * ((m - 1 : ℕ) * f z.2 ^ (m - 1 - 1))) * Cf a f z := by
  unfold Gf Cf
  rw [diffusionOperator_comp (ψ := fun v : ℝ => v ^ m) _ _ (hf.of_le ENat.LEInfty.out)
    (contDiff_id.pow m), deriv_pow_fun,
    ((hasDerivAt_pow (m - 1) (f z.2)).const_mul (m : ℝ)).deriv]

end EthierKurtz.C1


-- ===== KECalc =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.KE

variable {d : ℕ}

/-- The second-order operator written with the derivatives as arguments. -/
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
      refine mul_le_mul (C1.coord_le A i j) ?_ (abs_nonneg _) (norm_nonneg _)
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

lemma continuous_Lop {α : Type*} [TopologicalSpace α]
    {A : α → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {v : α → EuclideanSpace ℝ (Fin d)} {D1 : α → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {D2 : α → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hA : Continuous A) (hv : Continuous v) (h1 : Continuous D1) (h2 : Continuous D2) :
    Continuous (fun z => Lop (A z) (v z) (D1 z) (D2 z)) := by
  unfold Lop
  fun_prop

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

lemma diffOp_congr
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) :
    diffusionOperator a b f x = diffusionOperator a b g x := by
  have h1 : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  have h2 : ∀ v, (fun y => fderiv ℝ f y v) =ᶠ[𝓝 x] (fun y => fderiv ℝ g y v) :=
    fun v => h1.mono fun y hy => by simp [hy]
  unfold diffusionOperator
  simp only [(h2 _).fderiv_eq, h1.eq_of_nhds]

end EthierKurtz.KE


-- ===== KEMp =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.KE

variable {d : ℕ}

/-- A fixed bump: `1` on the unit ball, supported in the ball of radius `2`. -/
noncomputable def bump0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Cutoff at scale `n + 1`. -/
noncomputable def cut (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (bump0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) ((((n : ℝ) + 1)⁻¹) • x)

lemma cut_eq_comp (n : ℕ) : (cut n : EuclideanSpace ℝ (Fin d) → ℝ) =
    (bump0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) ∘
      ((((n : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
  funext x; simp [cut]

lemma contDiff_cut (n : ℕ) : ContDiff ℝ ∞ (cut n : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [cut_eq_comp]
  exact (bump0 (d := d)).contDiff.comp (ContinuousLinearMap.contDiff _)

lemma cut_eq_one (n : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ n + 1) : cut n x = 1 := by
  unfold cut
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  show ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ (by positivity)]; linarith

lemma cut_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ cut n x :=
  ContDiffBump.nonneg _

lemma cut_le_one (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : cut n x ≤ 1 :=
  ContDiffBump.le_one _

lemma hasCompactSupport_cut (n : ℕ) :
    HasCompactSupport (cut n : EuclideanSpace ℝ (Fin d) → ℝ) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * (n + 1)))
  intro x hx
  unfold cut
  apply ContDiffBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  show (2 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ * ‖x‖
  rw [le_inv_mul_iff₀ (by positivity)]; linarith

lemma cut_eventually_eq (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ n : ℕ in atTop, (cut n : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hball : Metric.ball x 1 ∈ 𝓝 x := Metric.ball_mem_nhds x one_pos
  filter_upwards [hball] with y hy
  apply cut_eq_one
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Uniform bounds for the iterated derivatives of the cutoffs. -/
lemma cut_iteratedFDeriv_bound (k : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ k (cut n : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ C := by
  have hb := (bump0 (d := d)).contDiff (n := (⊤ : ℕ∞))
  obtain ⟨C, hC⟩ := ((bump0 (d := d)).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) k
    ).exists_bound_of_continuous (hb.continuous_iteratedFDeriv
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
  refine ⟨max C 0, fun n x => ?_⟩
  rw [cut_eq_comp, ContinuousLinearMap.iteratedFDeriv_comp_right _ hb _
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖(((n : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ((n : ℝ) + 1)⁻¹ * ‖y‖ ≤ 1 * ‖y‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))
            (norm_nonneg _)
      _ = 1 * ‖y‖ := rfl
  have hprod : ∏ _i : Fin k,
      ‖(((n : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
  calc _ ≤ max C 0 * 1 := mul_le_mul ((hC _).trans (le_max_left _ _)) hprod
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_max_right _ _)
    _ = max C 0 := mul_one _

lemma norm_fderiv_fderiv_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

/-- Bounds for the first two derivatives of `f * cut n`, uniform in `n`. -/
lemma mul_cut_bound {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) :
    ∃ C : ℝ, ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (fun y => f y * cut n y) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => f y * cut n y)) x‖ ≤ C := by
  obtain ⟨C0, hC0⟩ := cut_iteratedFDeriv_bound (d := d) 0
  obtain ⟨C1, hC1⟩ := cut_iteratedFDeriv_bound (d := d) 1
  obtain ⟨C2, hC2⟩ := cut_iteratedFDeriv_bound (d := d) 2
  have hf0 : ∀ x, ‖iteratedFDeriv ℝ 0 f x‖ ≤ B := fun x => by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact (hB x).1
  have hf1 : ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B := fun x => by
    rw [norm_iteratedFDeriv_one]; exact (hB x).2.1
  have hf2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B := fun x => by
    rw [← norm_fderiv_fderiv_eq]; exact (hB x).2.2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  set D := max C0 (max C1 (max C2 0))
  have hD0 : ∀ n x, ‖iteratedFDeriv ℝ 0 (cut n : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ D :=
    fun n x => (hC0 n x).trans (le_max_left _ _)
  have hD1 : ∀ n x, ‖iteratedFDeriv ℝ 1 (cut n : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ D :=
    fun n x => (hC1 n x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hD2 : ∀ n x, ‖iteratedFDeriv ℝ 2 (cut n : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ D :=
    fun n x => (hC2 n x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  have hDnn : 0 ≤ D := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨4 * B * D, fun n x => ⟨?_, ?_⟩⟩
  · rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_mul_le hf (contDiff_cut n) x (by simp)).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self]
    nlinarith [mul_le_mul (hf0 x) (hD1 n x) (norm_nonneg _) hB0,
      mul_le_mul (hf1 x) (hD0 n x) (norm_nonneg _) hB0]
  · rw [norm_fderiv_fderiv_eq]
    refine (norm_iteratedFDeriv_mul_le hf (contDiff_cut n) x (ENat.LEInfty.out)).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
      show Nat.choose 2 1 = 2 from rfl, show (2:ℕ) - 1 = 1 from rfl, Nat.cast_ofNat]
    nlinarith [mul_le_mul (hf0 x) (hD2 n x) (norm_nonneg _) hB0,
      mul_le_mul (hf1 x) (hD1 n x) (norm_nonneg _) hB0,
      mul_le_mul (hf2 x) (hD0 n x) (norm_nonneg _) hB0]

variable {Ω : Type*} [MeasurableSpace Ω]

lemma Gf_eq_Lop
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    C1.Gf a b f z = Lop (a z) (b z) (fderiv ℝ f z.2) (fderiv ℝ (fderiv ℝ f) z.2) := by
  unfold C1.Gf; rw [diffOp_eq _ _ hf]

/-- The martingale identity (without history factors) for smooth test functions whose
first two derivatives are bounded, when the coefficients are bounded. -/
lemma mp_bounded
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b) {M : ℝ} (hab : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ w, (f (X t w) - f (X s w) - C1.PI (C1.Gf a b f) X s t w) ∂P = 0 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hab (0, 0)).1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  set fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n y => f y * cut n y with hfn
  have hfn_smooth : ∀ n, ContDiff ℝ ∞ (fn n) := fun n => hf.mul (contDiff_cut n)
  have hfn_supp : ∀ n, HasCompactSupport (fn n) := fun n => (hasCompactSupport_cut n).mul_left
  have hzero : ∀ n, ∫ w, (fn n (X t w) - fn n (X s w) - C1.PI (C1.Gf a b (fn n)) X s t w) ∂P
      = 0 := by
    intro n
    have := hX.2.2 (fn n) (hfn_smooth n) (hfn_supp n) s t hst 0 Fin.elim0 (fun i => i.elim0)
      Fin.elim0
    simpa [C1.PI_Gf_eq] using this
  obtain ⟨C, hC⟩ := mul_cut_bound hf hB
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0).1
  set K := ((d : ℝ) ^ 2 / 2) * M * C + C * M with hK
  have hGn : ∀ n z, |C1.Gf a b (fn n) z| ≤ K := by
    intro n z
    rw [Gf_eq_Lop a b ((hfn_smooth n).of_le (by exact_mod_cast ENat.LEInfty.out))]
    refine (abs_Lop_le _ _ _ _).trans ?_
    have h1 := (hab z).1; have h2 := (hab z).2
    have h3 := (hC n z.2).1; have h4 := (hC n z.2).2
    have : ((d : ℝ) ^ 2 / 2) * ‖a z‖ * ‖fderiv ℝ (fderiv ℝ (fn n)) z.2‖ ≤
        ((d : ℝ) ^ 2 / 2) * M * C :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h4 (by positivity)
        (by positivity)
    have : ‖fderiv ℝ (fn n) z.2‖ * ‖b z‖ ≤ C * M :=
      mul_le_mul h3 h2 (norm_nonneg (b z)) hC0
    rw [hK]; linarith
  have hXm := hX.1
  have hGm : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g → Measurable (C1.Gf a b g) :=
    fun g hg => (C1.measurable_gen a b ha hb hg).1
  -- pointwise convergence of the integrands
  have hpt : ∀ w, Tendsto (fun n => fn n (X t w) - fn n (X s w) - C1.PI (C1.Gf a b (fn n)) X s t w)
      atTop (𝓝 (f (X t w) - f (X s w) - C1.PI (C1.Gf a b f) X s t w)) := by
    intro w
    have hval : ∀ x, ∀ᶠ n in atTop, fn n x = f x := by
      intro x
      filter_upwards [cut_eventually_eq x] with n hn
      simp [hfn, hn.eq_of_nhds]
    refine ((tendsto_const_nhds.congr' ?_).sub (tendsto_const_nhds.congr' ?_)).sub ?_
    · filter_upwards [hval (X t w)] with n hn; exact hn.symm
    · filter_upwards [hval (X s w)] with n hn; exact hn.symm
    · unfold C1.PI
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
        intervalIntegrable_const ?_
      · exact Eventually.of_forall fun n =>
          ((hGm _ (hfn_smooth n)).comp ((measurable_real_toNNReal).prodMk
            (hXm.comp (measurable_real_toNNReal.prodMk measurable_const)))).aestronglyMeasurable
      · exact Eventually.of_forall fun n => Eventually.of_forall fun u _ => by
          rw [Real.norm_eq_abs]; exact hGn n _
      · refine Eventually.of_forall fun u _ => tendsto_const_nhds.congr' ?_
        filter_upwards [cut_eventually_eq (X u.toNNReal w)] with n hn
        unfold C1.Gf
        apply diffOp_congr
        filter_upwards [hn] with y hy
        simp [hfn, hy]
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (fun _ => B + B + K * ((t : ℝ) - s)) (fun n => ?_) (integrable_const _) (fun n => ?_)
    (Eventually.of_forall hpt)
  · rw [show (fun n => ∫ w, (fn n (X t w) - fn n (X s w) - C1.PI (C1.Gf a b (fn n)) X s t w) ∂P)
        = fun _ => (0 : ℝ) from funext hzero] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds)
  · have hXt := C1.measurable_eval' hXm t
    have hXs := C1.measurable_eval' hXm s
    exact ((((hfn_smooth n).continuous.measurable.comp hXt).sub
      ((hfn_smooth n).continuous.measurable.comp hXs)).sub
      (C1.measurable_PI hXm (hGm _ (hfn_smooth n)) s t)).aestronglyMeasurable
  · refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs]
    have hfb : ∀ x, |fn n x| ≤ B := by
      intro x
      simp only [hfn, abs_mul]
      calc |f x| * |cut n x| ≤ B * 1 := mul_le_mul (hB x).1
            (by rw [abs_of_nonneg (cut_nonneg n x)]; exact cut_le_one n x) (abs_nonneg _) hB0
        _ = B := mul_one B
    have hPI := C1.abs_PI_le (C1.Gf a b (fn n)) X (T := t) (M := K)
      (fun u _ x => hGn n (u, x)) hst le_rfl w
    calc |fn n (X t w) - fn n (X s w) - C1.PI (C1.Gf a b (fn n)) X s t w|
        ≤ |fn n (X t w)| + |fn n (X s w)| + |C1.PI (C1.Gf a b (fn n)) X s t w| := by
          refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ B + B + K * ((t : ℝ) - s) := by
          gcongr
          · exact hfb _
          · exact hfb _

end EthierKurtz.KE


-- ===== KEIdent =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.KE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Spatial gradient of a space-time function. -/
noncomputable def D1u (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  fderiv ℝ (fun x => u (z.1, x)) z.2

/-- Spatial Hessian of a space-time function. -/
noncomputable def D2u (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2

/-- Hypotheses on a space-time test function used in the time-dependent identity. -/
structure GoodFun (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (B : ℝ) : Prop where
  cont : Continuous u
  smooth : ∀ t, ContDiff ℝ ∞ (fun x => u (t, x))
  cont1 : Continuous (D1u u)
  cont2 : Continuous (D2u u)
  bound : ∀ z, |u z| ≤ B ∧ ‖D1u u z‖ ≤ B ∧ ‖D2u u z‖ ≤ B
  gmeas : Measurable g
  gbound : ∀ z, |g z| ≤ B
  gcont : ∀ r, Continuous (fun x => g (r, x))
  pde : ∀ (x : EuclideanSpace ℝ (Fin d)) (s t : ℝ), s ≤ t →
    u (t, x) - u (s, x) = ∫ r in s..t, g (r, x)

lemma integral_exp_neg (lam α β : ℝ) :
    ∫ r in α..β, lam * Real.exp (-(lam * r)) = Real.exp (-(lam * α)) - Real.exp (-(lam * β)) := by
  have hd : deriv (fun r : ℝ => -Real.exp (-(lam * r))) = fun r => lam * Real.exp (-(lam * r)) := by
    funext r
    rw [deriv.fun_neg, _root_.deriv_exp (by fun_prop)]
    simp; ring
  rw [intervalIntegral.integral_deriv_eq_sub' (fun r : ℝ => -Real.exp (-(lam * r))) hd
    (fun x _ => by fun_prop) (by fun_prop)]
  ring

/-- The integrand of one step of the partition argument. -/
noncomputable def Phi
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (lam α β r : ℝ) (w : Ω) : ℝ :=
  Real.exp (-(lam * β)) * g (r, X β.toNNReal w) - lam * Real.exp (-(lam * r)) *
    u (α, X β.toNNReal w) + Real.exp (-(lam * α)) *
    Lop (a (r.toNNReal, X r.toNNReal w)) (b (r.toNNReal, X r.toNNReal w))
      (D1u u (α, X r.toNNReal w)) (D2u u (α, X r.toNNReal w))

lemma measurable_comp_path {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) {ρ : ℝ × Ω → ℝ} (hρ : Measurable ρ) :
    Measurable (fun p : ℝ × Ω => X (ρ p).toNNReal p.2) :=
  hXm.comp ((measurable_real_toNNReal.comp hρ).prodMk measurable_snd)

lemma measurable_Phi
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hu : GoodFun u g B) (lam : ℝ)
    {α β : ℝ × Ω → ℝ} (hα : Measurable α) (hβ : Measurable β) :
    Measurable (fun p : ℝ × Ω => Phi a b X u g lam (α p) (β p) p.1 p.2) := by
  have hXβ := measurable_comp_path hXm hβ
  have hXr := measurable_comp_path hXm (measurable_fst (α := ℝ) (β := Ω))
  have hr' : Measurable (fun p : ℝ × Ω => p.1.toNNReal) := measurable_real_toNNReal.comp measurable_fst
  unfold Phi
  refine ((Measurable.mul ?_ ?_).sub (Measurable.mul ?_ ?_)).add (Measurable.mul ?_ ?_)
  · exact Real.measurable_exp.comp ((measurable_const.mul hβ).neg)
  · exact hu.gmeas.comp (measurable_fst.prodMk hXβ)
  · exact measurable_const.mul (Real.measurable_exp.comp ((measurable_const.mul measurable_fst).neg))
  · exact hu.cont.measurable.comp (hα.prodMk hXβ)
  · exact Real.measurable_exp.comp ((measurable_const.mul hα).neg)
  · exact measurable_Lop (ha.comp (hr'.prodMk hXr)) (hb.comp (hr'.prodMk hXr))
      (hu.cont1.measurable.comp (hα.prodMk hXr)) (hu.cont2.measurable.comp (hα.prodMk hXr))

lemma abs_Phi_le
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {M : ℝ} (hab : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hu : GoodFun u g B) {lam : ℝ}
    (hlam : 0 ≤ lam) {α β r : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (w : Ω) :
    |Phi a b X u g lam α β r w| ≤ B + lam * B + (((d : ℝ) ^ 2 / 2) * M * B + B * M) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hab (0, 0)).1
  have hB : 0 ≤ B := (abs_nonneg _).trans (hu.gbound 0)
  have he : ∀ s, 0 ≤ s → 0 ≤ Real.exp (-(lam * s)) ∧ Real.exp (-(lam * s)) ≤ 1 := fun s hs =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
  unfold Phi
  set z := (r.toNNReal, X r.toNNReal w)
  have hL := abs_Lop_le (a z) (b z) (D1u u (α, X r.toNNReal w)) (D2u u (α, X r.toNNReal w))
  have hL' : |Lop (a z) (b z) (D1u u (α, X r.toNNReal w)) (D2u u (α, X r.toNNReal w))| ≤
      ((d : ℝ) ^ 2 / 2) * M * B + B * M := by
    refine hL.trans ?_
    have h1 := (hab z).1; have h2 := (hab z).2
    have h3 := (hu.bound (α, X r.toNNReal w)).2.1
    have h4 := (hu.bound (α, X r.toNNReal w)).2.2
    have : ((d : ℝ) ^ 2 / 2) * ‖a z‖ * ‖D2u u (α, X r.toNNReal w)‖ ≤ ((d : ℝ) ^ 2 / 2) * M * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h4 (by positivity) (by positivity)
    have : ‖D1u u (α, X r.toNNReal w)‖ * ‖b z‖ ≤ B * M := mul_le_mul h3 h2 (by positivity) hB
    linarith
  have t1 : |Real.exp (-(lam * β)) * g (r, X β.toNNReal w)| ≤ B := by
    rw [abs_mul, abs_of_nonneg (he β hβ).1]
    calc _ ≤ 1 * B := mul_le_mul (he β hβ).2 (hu.gbound _) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  have t2 : |lam * Real.exp (-(lam * r)) * u (α, X β.toNNReal w)| ≤ lam * B := by
    rw [abs_mul, abs_mul, abs_of_nonneg hlam, abs_of_nonneg (he r hr).1]
    calc lam * Real.exp (-(lam * r)) * |u (α, X β.toNNReal w)| ≤ lam * 1 * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left (he r hr).2 hlam) (hu.bound _).1 (abs_nonneg _)
            (by positivity)
      _ = lam * B := by ring
  have t3 : |Real.exp (-(lam * α)) *
      Lop (a z) (b z) (D1u u (α, X r.toNNReal w)) (D2u u (α, X r.toNNReal w))| ≤
      ((d : ℝ) ^ 2 / 2) * M * B + B * M := by
    rw [abs_mul, abs_of_nonneg (he α hα).1]
    calc _ ≤ 1 * (((d : ℝ) ^ 2 / 2) * M * B + B * M) :=
          mul_le_mul (he α hα).2 hL' (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc _ ≤ |Real.exp (-(lam * β)) * g (r, X β.toNNReal w) - lam * Real.exp (-(lam * r)) *
        u (α, X β.toNNReal w)| + |Real.exp (-(lam * α)) *
          Lop (a z) (b z) (D1u u (α, X r.toNNReal w)) (D2u u (α, X r.toNNReal w))| :=
        abs_add_le _ _
    _ ≤ (B + lam * B) + (((d : ℝ) ^ 2 / 2) * M * B + B * M) :=
        add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3
    _ = _ := by ring

lemma intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C)
    (α β : ℝ) : IntervalIntegrable f volume α β := by
  refine ⟨?_, ?_⟩ <;>
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

lemma integrable_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

lemma intervalIntegrable_of_bound_pos {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ r, 0 < r → |f r| ≤ C) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    IntervalIntegrable f volume α β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ]
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs]; exact h r (lt_of_le_of_lt hα hr.1)

/-- Pointwise step identity in the time variable. -/
lemma time_step {u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hu : GoodFun u g B)
    (lam : ℝ) {α β : ℝ} (hαβ : α ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(lam * β)) * u (β, x) - Real.exp (-(lam * α)) * u (α, x) =
      ∫ r in α..β, (Real.exp (-(lam * β)) * g (r, x) -
        lam * Real.exp (-(lam * r)) * u (α, x)) := by
  have hgi : IntervalIntegrable (fun r => g (r, x)) volume α β :=
    intervalIntegrable_of_bound (hu.gmeas.comp (measurable_id.prodMk measurable_const))
      (fun r => hu.gbound _) α β
  have hei : IntervalIntegrable (fun r => lam * Real.exp (-(lam * r))) volume α β := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_sub (hgi.const_mul _) (hei.mul_const _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_exp_neg, ← hu.pde x α β hαβ]
  ring

variable (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- One step of the partition argument. -/
lemma step_identity (ha : Measurable a) (hb : Measurable b) {M : ℝ}
    (hab : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hu : GoodFun u g B) {lam : ℝ}
    (hlam : 0 ≤ lam) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    ∫ w, Real.exp (-(lam * β)) * u (β, X β.toNNReal w) ∂P -
      ∫ w, Real.exp (-(lam * α)) * u (α, X α.toNNReal w) ∂P =
    ∫ w, (∫ r in α..β, Phi a b X u g lam α β r w) ∂P := by
  have hβ : 0 ≤ β := hα.trans hαβ
  have hXm := hX.1
  have hB : 0 ≤ B := (abs_nonneg _).trans (hu.gbound 0)
  have hXβ := C1.measurable_eval' hXm β.toNNReal
  have hXα := C1.measurable_eval' hXm α.toNNReal
  have humeas : ∀ t, Measurable (fun x => u (t, x)) := fun t =>
    hu.cont.measurable.comp (measurable_const.prodMk measurable_id)
  have hint : ∀ (t : ℝ) (c : ℝ) {Y : Ω → EuclideanSpace ℝ (Fin d)}, Measurable Y →
      Integrable (fun w => c * u (t, Y w)) P := by
    intro t c Y hY
    exact (integrable_of_bound ((humeas t).comp hY) (fun w => (hu.bound _).1)).const_mul c
  -- the martingale identity for the frozen test function `u(α, ·)`
  have hf : ContDiff ℝ ∞ (fun x => u (α, x)) := hu.smooth α
  have hfB : ∀ x, |u (α, x)| ≤ B ∧ ‖fderiv ℝ (fun x => u (α, x)) x‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fun x => u (α, x))) x‖ ≤ B := fun x => hu.bound (α, x)
  have hmp := mp_bounded a b ha hb hab hX hf hfB (s := α.toNNReal) (t := β.toNNReal)
    (Real.toNNReal_le_toNNReal hαβ)
  have hPI : ∀ w, C1.PI (C1.Gf a b (fun x => u (α, x))) X α.toNNReal β.toNNReal w =
      ∫ r in α..β, Lop (a (r.toNNReal, X r.toNNReal w)) (b (r.toNNReal, X r.toNNReal w))
        (D1u u (α, X r.toNNReal w)) (D2u u (α, X r.toNNReal w)) := by
    intro w
    unfold C1.PI
    rw [Real.coe_toNNReal _ hα, Real.coe_toNNReal _ hβ]
    congr 1; funext r
    rw [Gf_eq_Lop a b (hf.of_le (by exact_mod_cast ENat.LEInfty.out))]
    rfl
  have hLm : Measurable (fun p : ℝ × Ω => Lop (a (p.1.toNNReal, X p.1.toNNReal p.2))
      (b (p.1.toNNReal, X p.1.toNNReal p.2)) (D1u u (α, X p.1.toNNReal p.2))
      (D2u u (α, X p.1.toNNReal p.2))) := by
    have hXr := measurable_comp_path hXm (measurable_fst (α := ℝ) (β := Ω))
    have hr' : Measurable (fun p : ℝ × Ω => p.1.toNNReal) :=
      measurable_real_toNNReal.comp measurable_fst
    exact measurable_Lop (ha.comp (hr'.prodMk hXr)) (hb.comp (hr'.prodMk hXr))
      (hu.cont1.measurable.comp (measurable_const.prodMk hXr))
      (hu.cont2.measurable.comp (measurable_const.prodMk hXr))
  have hLb : ∀ p : ℝ × Ω, |Lop (a (p.1.toNNReal, X p.1.toNNReal p.2))
      (b (p.1.toNNReal, X p.1.toNNReal p.2)) (D1u u (α, X p.1.toNNReal p.2))
      (D2u u (α, X p.1.toNNReal p.2))| ≤ ((d : ℝ) ^ 2 / 2) * M * B + B * M := by
    intro p
    have hM : 0 ≤ M := (norm_nonneg _).trans (hab (0, 0)).1
    set z := (p.1.toNNReal, X p.1.toNNReal p.2)
    refine (abs_Lop_le _ _ _ _).trans ?_
    have h1 := (hab z).1; have h2 := (hab z).2
    have h3 := (hu.bound (α, X p.1.toNNReal p.2)).2.1
    have h4 := (hu.bound (α, X p.1.toNNReal p.2)).2.2
    have : ((d : ℝ) ^ 2 / 2) * ‖a z‖ * ‖D2u u (α, X p.1.toNNReal p.2)‖ ≤
        ((d : ℝ) ^ 2 / 2) * M * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h4 (by positivity) (by positivity)
    have : ‖D1u u (α, X p.1.toNNReal p.2)‖ * ‖b z‖ ≤ B * M :=
      mul_le_mul h3 h2 (by positivity) hB
    linarith
  -- integrability of the path integral of the frozen generator
  have hPIm : Measurable (fun w => ∫ r in α..β, Lop (a (r.toNNReal, X r.toNNReal w))
      (b (r.toNNReal, X r.toNNReal w)) (D1u u (α, X r.toNNReal w))
      (D2u u (α, X r.toNNReal w))) := by
    have hsm := hLm.stronglyMeasurable
    simp only [intervalIntegral]
    exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc α β))).measurable).sub
      ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc β α))).measurable)
  have hPIb : ∀ w, |∫ r in α..β, Lop (a (r.toNNReal, X r.toNNReal w))
      (b (r.toNNReal, X r.toNNReal w)) (D1u u (α, X r.toNNReal w))
      (D2u u (α, X r.toNNReal w))| ≤ (((d : ℝ) ^ 2 / 2) * M * B + B * M) * |β - α| := by
    intro w
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => by
      rw [Real.norm_eq_abs]; exact hLb (r, w))
  have hmp' : ∫ w, (u (α, X β.toNNReal w) - u (α, X α.toNNReal w)) ∂P =
      ∫ w, (∫ r in α..β, Lop (a (r.toNNReal, X r.toNNReal w)) (b (r.toNNReal, X r.toNNReal w))
        (D1u u (α, X r.toNNReal w)) (D2u u (α, X r.toNNReal w))) ∂P := by
    have hI1 : Integrable (fun w => u (α, X β.toNNReal w) - u (α, X α.toNNReal w)) P := by
      exact (integrable_of_bound ((humeas α).comp hXβ) (fun w => (hu.bound _).1)).sub
        (integrable_of_bound ((humeas α).comp hXα) (fun w => (hu.bound _).1))
    have hI2 := integrable_of_bound (μ := P) hPIm hPIb
    rw [← sub_eq_zero, ← integral_sub hI1 hI2]
    simpa [hPI] using hmp
  -- the time part, pointwise
  have htime : ∀ w, Real.exp (-(lam * β)) * u (β, X β.toNNReal w) -
      Real.exp (-(lam * α)) * u (α, X β.toNNReal w) =
      ∫ r in α..β, (Real.exp (-(lam * β)) * g (r, X β.toNNReal w) -
        lam * Real.exp (-(lam * r)) * u (α, X β.toNNReal w)) :=
    fun w => time_step hu lam hαβ _
  -- assemble
  have hsplit : ∀ w, (∫ r in α..β, Phi a b X u g lam α β r w) =
      (∫ r in α..β, (Real.exp (-(lam * β)) * g (r, X β.toNNReal w) -
        lam * Real.exp (-(lam * r)) * u (α, X β.toNNReal w))) +
      Real.exp (-(lam * α)) * ∫ r in α..β, Lop (a (r.toNNReal, X r.toNNReal w))
        (b (r.toNNReal, X r.toNNReal w)) (D1u u (α, X r.toNNReal w))
        (D2u u (α, X r.toNNReal w)) := by
    intro w
    rw [← intervalIntegral.integral_const_mul]
    unfold Phi
    refine intervalIntegral.integral_add ?_ ?_
    · exact ((intervalIntegrable_of_bound (hu.gmeas.comp (measurable_id.prodMk measurable_const))
        (fun r => hu.gbound _) α β).const_mul _).sub
        ((Continuous.intervalIntegrable (by fun_prop) α β).mul_const _)
    · exact (intervalIntegrable_of_bound (hLm.comp (measurable_id.prodMk measurable_const))
        (fun r => hLb (r, w)) α β).const_mul _
  have hIβ := hint β (Real.exp (-(lam * β))) hXβ
  have hIα := hint α (Real.exp (-(lam * α))) hXα
  have hIαβ := hint α (Real.exp (-(lam * α))) hXβ
  have hI2 := integrable_of_bound (μ := P) hPIm hPIb
  have htm : Integrable (fun w => Real.exp (-(lam * β)) * u (β, X β.toNNReal w) -
      Real.exp (-(lam * α)) * u (α, X β.toNNReal w)) P := hIβ.sub hIαβ
  have hu1 : Integrable (fun w => u (α, X β.toNNReal w)) P :=
    integrable_of_bound ((humeas α).comp hXβ) (fun w => (hu.bound _).1)
  have hu2 : Integrable (fun w => u (α, X α.toNNReal w)) P :=
    integrable_of_bound ((humeas α).comp hXα) (fun w => (hu.bound _).1)
  calc ∫ w, Real.exp (-(lam * β)) * u (β, X β.toNNReal w) ∂P -
        ∫ w, Real.exp (-(lam * α)) * u (α, X α.toNNReal w) ∂P
      = ∫ w, (Real.exp (-(lam * β)) * u (β, X β.toNNReal w) -
          Real.exp (-(lam * α)) * u (α, X β.toNNReal w)) ∂P +
        Real.exp (-(lam * α)) * ∫ w, (u (α, X β.toNNReal w) - u (α, X α.toNNReal w)) ∂P := by
        rw [integral_sub hIβ hIαβ, integral_sub hu1 hu2]
        simp only [integral_const_mul]
        ring
    _ = ∫ w, (∫ r in α..β, Phi a b X u g lam α β r w) ∂P := by
        rw [hmp', ← integral_const_mul, ← integral_add htm (hI2.const_mul _)]
        congr 1; funext w
        rw [hsplit w, htime w]

/-- Grid point to the left of `r` (for `r` in `(kτ, (k+1)τ]` it is `kτ`). -/
noncomputable def kap (τ r : ℝ) : ℝ := τ * (((⌈r / τ⌉ : ℤ) : ℝ) - 1)

lemma kap_eq {τ : ℝ} (hτ : 0 < τ) (k : ℕ) {r : ℝ} (hr : r ∈ Set.Ioc ((k : ℝ) * τ) ((k + 1) * τ)) :
    kap τ r = k * τ := by
  unfold kap
  have hc : ⌈r / τ⌉ = (k : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · rw [lt_div_iff₀ hτ]; linarith [hr.1]
    · rw [div_le_iff₀ hτ]; linarith [hr.2]
  rw [hc]; push_cast; ring

lemma kap_bounds {τ : ℝ} (hτ : 0 < τ) (r : ℝ) : r - τ ≤ kap τ r ∧ kap τ r < r := by
  unfold kap
  have h1 := Int.le_ceil (r / τ)
  have h2 := Int.ceil_lt_add_one (r / τ)
  constructor
  · have : r / τ - 1 ≤ ((⌈r / τ⌉ : ℤ) : ℝ) - 1 := by linarith
    have := mul_le_mul_of_nonneg_left this hτ.le
    rwa [mul_sub, mul_div_cancel₀ _ hτ.ne', mul_one] at this
  · have : ((⌈r / τ⌉ : ℤ) : ℝ) - 1 < r / τ := by linarith
    have := mul_lt_mul_of_pos_left this hτ
    rwa [mul_div_cancel₀ _ hτ.ne'] at this

lemma kap_nonneg {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) : 0 ≤ kap τ r := by
  unfold kap
  have : (1 : ℤ) ≤ ⌈r / τ⌉ := Int.one_le_ceil_iff.mpr (div_pos hr hτ)
  have : (1 : ℝ) ≤ ((⌈r / τ⌉ : ℤ) : ℝ) := by exact_mod_cast this
  nlinarith

lemma measurable_kap (τ : ℝ) : Measurable (kap τ) := by
  unfold kap
  exact measurable_const.mul ((measurable_from_top.comp
    (Int.measurable_ceil.comp (measurable_id.div_const τ))).sub measurable_const)

lemma continuous_Phi_ab
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXc : ∀ w, Continuous (fun t => X t w))
    {u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hu : GoodFun u g B) (lam r : ℝ) (w : Ω) :
    Continuous (fun q : ℝ × ℝ => Phi a b X u g lam q.1 q.2 r w) := by
  have hXβ : Continuous (fun q : ℝ × ℝ => X q.2.toNNReal w) :=
    (hXc w).comp (continuous_real_toNNReal.comp continuous_snd)
  unfold Phi
  refine ((Continuous.mul (by fun_prop) ((hu.gcont r).comp hXβ)).sub
    (Continuous.mul continuous_const (hu.cont.comp (continuous_fst.prodMk hXβ)))).add
    (Continuous.mul (by fun_prop) ?_)
  exact continuous_Lop continuous_const continuous_const
    (hu.cont1.comp (continuous_fst.prodMk continuous_const))
    (hu.cont2.comp (continuous_fst.prodMk continuous_const))

/-- The time-dependent martingale identity on `[0, T]`. -/
theorem time_identity (ha : Measurable a) (hb : Measurable b) {M : ℝ}
    (hab : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X) (hXc : ∀ w, Continuous (fun t => X t w))
    {u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hu : GoodFun u g B) {lam : ℝ}
    (hlam : 0 ≤ lam) {T : ℝ} (hT : 0 ≤ T) :
    ∫ w, Real.exp (-(lam * T)) * u (T, X T.toNNReal w) ∂P -
      ∫ w, Real.exp (-(lam * 0)) * u (0, X (0 : ℝ).toNNReal w) ∂P =
    ∫ w, (∫ r in (0 : ℝ)..T, Phi a b X u g lam r r r w) ∂P := by
  rcases hT.eq_or_lt with hT0 | hTpos
  · subst hT0; simp
  have hXm := hX.1
  set F : ℝ → ℝ := fun t => ∫ w, Real.exp (-(lam * t)) * u (t, X t.toNNReal w) ∂P with hF
  set K := B + lam * B + (((d : ℝ) ^ 2 / 2) * M * B + B * M) with hK
  set τ : ℕ → ℝ := fun N => T / ((N : ℝ) + 1) with hτdef
  have hτ : ∀ N, 0 < τ N := fun N => div_pos hTpos (by positivity)
  set Ψ : ℕ → ℝ → Ω → ℝ := fun N r w =>
    Phi a b X u g lam (kap (τ N) r) (kap (τ N) r + τ N) r w with hΨ
  have hΨm : ∀ N, Measurable (fun p : ℝ × Ω => Ψ N p.1 p.2) := fun N =>
    measurable_Phi a b ha hb hXm hu lam ((measurable_kap _).comp measurable_fst)
      (((measurable_kap _).comp measurable_fst).add measurable_const)
  have hΨb : ∀ N r w, 0 < r → |Ψ N r w| ≤ K := by
    intro N r w hr
    exact abs_Phi_le a b hab X hu hlam (kap_nonneg (hτ N) hr)
      (add_nonneg (kap_nonneg (hτ N) hr) (hτ N).le) hr.le w
  have hlimm : Measurable (fun p : ℝ × Ω => Phi a b X u g lam p.1 p.1 p.1 p.2) :=
    measurable_Phi a b ha hb hXm hu lam measurable_fst measurable_fst
  -- measurability of the path integrals
  have hPIm : ∀ {φ : ℝ × Ω → ℝ}, Measurable φ → Measurable (fun w => ∫ r in (0 : ℝ)..T, φ (r, w)) := by
    intro φ hφ
    have hsm : StronglyMeasurable (Function.uncurry fun r w => φ (r, w)) := hφ.stronglyMeasurable
    simp only [intervalIntegral]
    exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc 0 T))).measurable).sub
      ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc T 0))).measurable)
  have hPIb : ∀ {φ : ℝ × Ω → ℝ}, (∀ r w, 0 < r → |φ (r, w)| ≤ K) →
      ∀ w, |∫ r in (0 : ℝ)..T, φ (r, w)| ≤ K * |T - 0| := by
    intro φ hφ w
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => ?_)
    rw [Set.uIoc_of_le hT] at hr
    rw [Real.norm_eq_abs]; exact hφ r w hr.1
  -- for every `N` the left side equals the Riemann-type expression
  have hN : ∀ N : ℕ, F T - F 0 = ∫ w, (∫ r in (0 : ℝ)..T, Ψ N r w) ∂P := by
    intro N
    have hTN : ((N : ℝ) + 1) * τ N = T := by
      simp only [hτdef]; field_simp
    have htel : F T - F 0 = ∑ k ∈ Finset.range (N + 1),
        (F (((k : ℝ) + 1) * τ N) - F ((k : ℝ) * τ N)) := by
      have := Finset.sum_range_sub (fun k : ℕ => F ((k : ℝ) * τ N)) (N + 1)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at this
      rw [this, hTN]
    have hstep : ∀ k : ℕ, F (((k : ℝ) + 1) * τ N) - F ((k : ℝ) * τ N) =
        ∫ w, (∫ r in ((k : ℝ) * τ N)..(((k : ℝ) + 1) * τ N), Ψ N r w) ∂P := by
      intro k
      have hk0 : 0 ≤ (k : ℝ) * τ N := mul_nonneg k.cast_nonneg (hτ N).le
      have hkk : (k : ℝ) * τ N ≤ ((k : ℝ) + 1) * τ N := by nlinarith [hτ N]
      rw [hF]
      simp only
      rw [step_identity a b ha hb hab hX hu hlam hk0 hkk]
      congr 1; funext w
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
      rw [Set.uIoc_of_le hkk] at hr
      simp only [hΨ, kap_eq (hτ N) k hr]
      congr 1; ring
    have hint : ∀ k : ℕ, Integrable (fun w => ∫ r in ((k : ℝ) * τ N)..(((k : ℝ) + 1) * τ N),
        Ψ N r w) P := by
      intro k
      have hk0 : 0 ≤ (k : ℝ) * τ N := mul_nonneg k.cast_nonneg (hτ N).le
      have hkk : (k : ℝ) * τ N ≤ ((k : ℝ) + 1) * τ N := by nlinarith [hτ N]
      have hsm := (hΨm N).stronglyMeasurable
      refine Integrable.of_bound ?_ (K * |((k : ℝ) + 1) * τ N - (k : ℝ) * τ N|)
        (Eventually.of_forall fun w => ?_)
      · simp only [intervalIntegral]
        exact (((hsm.integral_prod_left
          (μ := volume.restrict (Set.Ioc ((k : ℝ) * τ N) (((k : ℝ) + 1) * τ N)))).measurable).sub
          ((hsm.integral_prod_left
          (μ := volume.restrict (Set.Ioc (((k : ℝ) + 1) * τ N) ((k : ℝ) * τ N)))).measurable)
          ).aestronglyMeasurable
      · refine intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => ?_)
        rw [Set.uIoc_of_le hkk] at hr
        rw [Real.norm_eq_abs]
        exact hΨb N r w (lt_of_le_of_lt hk0 hr.1)
    rw [htel, Finset.sum_congr rfl (fun k _ => hstep k), ← integral_finsetSum _ (fun k _ => hint k)]
    congr 1; funext w
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun r => Ψ N r w) (a := fun k : ℕ => (k : ℝ) * τ N) (n := N + 1) (fun k _ => by
        exact intervalIntegrable_of_bound_pos ((hΨm N).comp (measurable_id.prodMk measurable_const))
          (fun r hr => hΨb N r w hr) (mul_nonneg k.cast_nonneg (hτ N).le)
          (by push_cast; nlinarith [hτ N]))
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at this
    rw [hTN] at this
    rw [← this]
  -- passage to the limit
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
    refine h.congr (fun N => ?_)
    simp [hτdef, Function.comp]
  have hκ : ∀ r, Tendsto (fun N => kap (τ N) r) atTop (𝓝 r) := by
    intro r
    have hlow : Tendsto (fun N => r - τ N) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub hτ0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun N => (kap_bounds (hτ N) r).1) (fun N => (kap_bounds (hτ N) r).2.le)
  have hlim : Tendsto (fun N => ∫ w, (∫ r in (0 : ℝ)..T, Ψ N r w) ∂P) atTop
      (𝓝 (∫ w, (∫ r in (0 : ℝ)..T, Phi a b X u g lam r r r w) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K * |T - 0|)
      (fun N => (hPIm (φ := fun p => Ψ N p.1 p.2) (hΨm N)).aestronglyMeasurable)
      (integrable_const _) (fun N => Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]; exact hPIb (φ := fun p => Ψ N p.1 p.2)
          (fun r w hr => hΨb N r w hr) w) (Eventually.of_forall fun w => ?_)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (Eventually.of_forall fun N =>
        ((hΨm N).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun N => Eventually.of_forall fun r hr => ?_)
      intervalIntegrable_const (Eventually.of_forall fun r _ => ?_)
    · rw [Set.uIoc_of_le hT] at hr
      rw [Real.norm_eq_abs]; exact hΨb N r w hr.1
    · have hpair : Tendsto (fun N => (kap (τ N) r, kap (τ N) r + τ N)) atTop (𝓝 (r, r)) := by
        refine (hκ r).prodMk_nhds ?_
        simpa using (hκ r).add hτ0
      have h2 := ((continuous_Phi_ab a b hXc hu lam r w).tendsto (r, r)).comp hpair
      exact h2
  show F T - F 0 = _
  have hconst : (fun N => ∫ w, (∫ r in (0 : ℝ)..T, Ψ N r w) ∂P) = fun _ => F T - F 0 :=
    funext fun N => (hN N).symm
  rw [hconst] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end EthierKurtz.KE


-- ===== KERes =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.KE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

lemma Phi_diag (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (lam r : ℝ) (w : Ω) :
    Phi a b X u g lam r r r w = Real.exp (-(lam * r)) * (g (r, X r.toNNReal w) -
      lam * u (r, X r.toNNReal w) + Lop (a (r.toNNReal, X r.toNNReal w))
        (b (r.toNNReal, X r.toNNReal w)) (D1u u (r, X r.toNNReal w))
        (D2u u (r, X r.toNNReal w))) := by
  unfold Phi; ring

/-- The resolvent form of the time-dependent identity: letting `T → ∞`. -/
theorem resolvent_identity (ha : Measurable a) (hb : Measurable b) {M : ℝ}
    (hab : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X) (hXc : ∀ w, Continuous (fun t => X t w))
    {u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hu : GoodFun u g B) {lam : ℝ}
    (hlam : 0 < lam) :
    ∫ w, u (0, X 0 w) ∂P + ∫ w, (∫ r in Set.Ioi (0 : ℝ), Phi a b X u g lam r r r w) ∂P = 0 := by
  have hXm := hX.1
  set K := B + lam * B + (((d : ℝ) ^ 2 / 2) * M * B + B * M) with hK
  have hB : 0 ≤ B := (abs_nonneg _).trans (hu.gbound 0)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hab (0, 0)).1
  have hK0 : 0 ≤ K := by positivity
  have hPhim : Measurable (fun p : ℝ × Ω => Phi a b X u g lam p.1 p.1 p.1 p.2) :=
    measurable_Phi a b ha hb hXm hu lam measurable_fst measurable_fst
  -- decay bound on the diagonal integrand
  have hdec : ∀ r w, 0 ≤ r → |Phi a b X u g lam r r r w| ≤ K * Real.exp (-(lam * r)) := by
    intro r w hr
    have h1 := abs_Phi_le a b hab X hu hlam.le hr hr hr w
    rw [Phi_diag] at h1 ⊢
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at ⊢
    -- bound the bracket directly
    have hbr : |g (r, X r.toNNReal w) - lam * u (r, X r.toNNReal w) +
        Lop (a (r.toNNReal, X r.toNNReal w)) (b (r.toNNReal, X r.toNNReal w))
          (D1u u (r, X r.toNNReal w)) (D2u u (r, X r.toNNReal w))| ≤ K := by
      have := abs_Phi_le a b hab X hu hlam.le (α := r) (β := r) (r := r) hr hr hr w
      -- evaluate `Phi` at `λ`-free reference: use the bracket bound from components
      set z := (r.toNNReal, X r.toNNReal w)
      have hL : |Lop (a z) (b z) (D1u u (r, X r.toNNReal w)) (D2u u (r, X r.toNNReal w))| ≤
          ((d : ℝ) ^ 2 / 2) * M * B + B * M := by
        refine (abs_Lop_le _ _ _ _).trans ?_
        have h1 := (hab z).1; have h2 := (hab z).2
        have h3 := (hu.bound (r, X r.toNNReal w)).2.1
        have h4 := (hu.bound (r, X r.toNNReal w)).2.2
        have : ((d : ℝ) ^ 2 / 2) * ‖a z‖ * ‖D2u u (r, X r.toNNReal w)‖ ≤
            ((d : ℝ) ^ 2 / 2) * M * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h4 (by positivity)
            (by positivity)
        have : ‖D1u u (r, X r.toNNReal w)‖ * ‖b z‖ ≤ B * M := mul_le_mul h3 h2 (by positivity) hB
        linarith
      have hg := hu.gbound (r, X r.toNNReal w)
      have hu1 := (hu.bound (r, X r.toNNReal w)).1
      calc _ ≤ |g (r, X r.toNNReal w)| + |lam * u (r, X r.toNNReal w)| +
            |Lop (a z) (b z) (D1u u (r, X r.toNNReal w)) (D2u u (r, X r.toNNReal w))| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ B + lam * B + (((d : ℝ) ^ 2 / 2) * M * B + B * M) := by
            rw [abs_mul, abs_of_pos hlam]
            gcongr
    calc Real.exp (-(lam * r)) * |_| ≤ Real.exp (-(lam * r)) * K :=
          mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le
      _ = K * Real.exp (-(lam * r)) := mul_comm _ _
  have hexpInt : IntegrableOn (fun r : ℝ => K * Real.exp (-(lam * r))) (Set.Ioi 0) := by
    have := (integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0)
    refine IntegrableOn.congr_fun (this.const_mul K) (fun r _ => ?_) measurableSet_Ioi
    ring_nf
  have hInt : ∀ w, IntegrableOn (fun r => Phi a b X u g lam r r r w) (Set.Ioi 0) := by
    intro w
    refine Integrable.mono' hexpInt
      ((hPhim.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]; exact hdec r w (le_of_lt hr)
  -- integrated bound
  have hIb : ∀ T : ℝ, 0 ≤ T → ∀ w, |∫ r in (0 : ℝ)..T, Phi a b X u g lam r r r w| ≤ K / lam := by
    intro T hT w
    rw [intervalIntegral.integral_of_le hT, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ r in Set.Ioc 0 T, ‖Phi a b X u g lam r r r w‖
        ≤ ∫ r in Set.Ioi 0, K * Real.exp (-(lam * r)) := by
          refine (setIntegral_mono_on ((hInt w).mono_set Set.Ioc_subset_Ioi_self).norm
            (hexpInt.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
            (fun r hr => by rw [Real.norm_eq_abs]; exact hdec r w hr.1.le)).trans ?_
          exact setIntegral_mono_set hexpInt (Eventually.of_forall fun r => by positivity)
            (Set.Ioc_subset_Ioi_self.eventuallyLE)
      _ = K / lam := by
          rw [integral_const_mul]
          have := integral_exp_mul_Ioi (a := -lam) (by linarith) 0
          simp only [neg_mul, mul_zero, Real.exp_zero] at this
          have e : (fun r => Real.exp (-(lam * r))) = fun r => Real.exp (-lam * r) := by
            funext r; ring_nf
          simp only [e] at *
          rw [this]
          field_simp
  have hPIm : Measurable (fun w => ∫ r in (0 : ℝ)..(0 : ℝ), Phi a b X u g lam r r r w) := by
    simp
  -- measurability of the truncated integrals
  have hTm : ∀ T : ℝ, Measurable (fun w => ∫ r in (0 : ℝ)..T, Phi a b X u g lam r r r w) := by
    intro T
    have hsm : StronglyMeasurable (Function.uncurry fun r w => Phi a b X u g lam r r r w) :=
      hPhim.stronglyMeasurable
    simp only [intervalIntegral]
    exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc 0 T))).measurable).sub
      ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc T 0))).measurable)
  -- the identity on `[0, n]`
  have hid : ∀ n : ℕ, ∫ w, Real.exp (-(lam * n)) * u (n, X (n : ℝ).toNNReal w) ∂P -
      ∫ w, u (0, X 0 w) ∂P = ∫ w, (∫ r in (0 : ℝ)..n, Phi a b X u g lam r r r w) ∂P := by
    intro n
    have := time_identity a b ha hb hab hX hXc hu hlam.le (T := n) n.cast_nonneg
    simpa using this
  have hlimL : Tendsto (fun n : ℕ => ∫ w, Real.exp (-(lam * n)) * u (n, X (n : ℝ).toNNReal w) ∂P)
      atTop (𝓝 0) := by
    have hb' : ∀ n : ℕ, |∫ w, Real.exp (-(lam * n)) * u (n, X (n : ℝ).toNNReal w) ∂P| ≤
        Real.exp (-(lam * n)) * B := by
      intro n
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := Real.exp (-(lam * n)) * B)
        (Eventually.of_forall fun w => ?_)).trans (by simp)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hu.bound _).1 (Real.exp_pos _).le
    have h0 : Tendsto (fun n : ℕ => Real.exp (-(lam * n)) * B) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => -(lam * n)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hlam)
      simpa using (Real.tendsto_exp_atBot.comp this).mul_const B
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hb' n) h0
  have hlimR : Tendsto (fun n : ℕ => ∫ w, (∫ r in (0 : ℝ)..n, Phi a b X u g lam r r r w) ∂P)
      atTop (𝓝 (∫ w, (∫ r in Set.Ioi (0 : ℝ), Phi a b X u g lam r r r w) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K / lam)
      (fun n => (hTm n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]; exact hIb n n.cast_nonneg w)
      (Eventually.of_forall fun w => ?_)
    exact intervalIntegral_tendsto_integral_Ioi 0 (hInt w) tendsto_natCast_atTop_atTop
  have := (hlimL.sub tendsto_const_nhds).congr (fun n => hid n)
  have huniq := tendsto_nhds_unique this hlimR
  linarith

end EthierKurtz.KE


-- ===== KEOcc =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.KE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The resolvent (occupation) functional of a process. -/
noncomputable def Lam (lam : ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ w, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)) ∂P

/-- Bounded measurable space-time functions. -/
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

end EthierKurtz.KE


-- ===== KEMoll =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.KE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Spatial translate of a space-time function. -/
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

/-- Mollified occupation functional. -/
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

lemma Ld_mono (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hρ : Integrable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ}
    (hφ : BM φ C) (hψ : BM ψ D) (hle : ∀ z, φ z ≤ ψ z) :
    Ld lam P X ρ φ ≤ Ld lam P X ρ ψ :=
  integral_mono (Ld_integrable hlam hXm hρ hφ) (Ld_integrable hlam hXm hρ hψ) (fun y =>
    mul_le_mul_of_nonneg_left (Lam_mono hlam hXm (hφ.shift y) (hψ.shift y)
      (fun z => hle _)) (hρ0 y))

lemma abs_Ld_le_Ld (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hρ : Integrable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ}
    (hφ : BM φ C) (hψ : BM ψ D) (hle : ∀ z, |φ z| ≤ ψ z) :
    |Ld lam P X ρ φ| ≤ Ld lam P X ρ ψ := by
  rw [abs_le]
  constructor
  · have hn : BM (fun z => (-1) * φ z) C :=
      ⟨measurable_const.mul hφ.meas, fun z => by rw [abs_mul]; simpa using hφ.bound z⟩
    have := Ld_mono (P := P) hlam hXm hρ hρ0 hn hψ
      (fun z => by have := hle z; rw [abs_le] at this; linarith)
    rw [Ld_smul] at this; linarith
  · exact Ld_mono hlam hXm hρ hρ0 hφ hψ (fun z => (le_abs_self _).trans (hle z))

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

/-- Hölder bound along one path. -/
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



/-- A priori bound for the mollified functional. -/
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

end EthierKurtz.KE


-- ===== KEKry =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace EthierKurtz.KE

variable {d : ℕ}

/-- The one-step improvement of a real `L^p` bound, by density of smooth compactly supported
functions. -/
lemma iterate_step {p : ℝ} (hp : 1 ≤ p) (F : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (hsub : ∀ φ ψ C D, BM φ C → BM ψ D → F (fun z => φ z - ψ z) = F φ - F ψ)
    {C₀ : ℝ}
    (hstep : ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ g₀ B, BM g₀ B ∧ 2 * eLpNorm g₀ (ENNReal.ofReal p) volume ≤
          eLpNorm h (ENNReal.ofReal p) volume ∧
        |F h| ≤ C₀ * (eLpNorm h (ENNReal.ofReal p) volume).toReal + |F g₀|)
    {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ c * (eLpNorm φ (ENNReal.ofReal p) volume).toReal) (hC₀ : 0 ≤ C₀) :
    ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ (C₀ + c / 2) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
  intro φ C hφ hfin
  set pp := ENNReal.ofReal p with hpp
  have hpp1 : 1 ≤ pp := by rw [hpp]; simpa using ENNReal.ofReal_le_ofReal hp
  have hpptop : pp ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem : MemLp φ pp volume := ⟨hφ.meas.aestronglyMeasurable, lt_top_iff_ne_top.2 hfin⟩
  set N := (eLpNorm φ pp volume).toReal with hN
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη' : 0 < η / (2 * c + C₀ + 1) := by positivity
  obtain ⟨h, hhc, hhs, hhd⟩ := hmem.exist_eLpNorm_sub_le hpptop hpp1 hη'
  obtain ⟨Bh, hBh⟩ := hhs.continuous.bounded_above_of_compact_support hhc
  have hhBM : BM h Bh := ⟨hhs.continuous.measurable, fun z => by
    simpa [Real.norm_eq_abs] using hBh z⟩
  have hdBM : BM (fun z => φ z - h z) (C + Bh) := ⟨hφ.meas.sub hhBM.meas, fun z =>
    (abs_sub _ _).trans (add_le_add (hφ.bound z) (hhBM.bound z))⟩
  obtain ⟨g₀, B, hg₀, hg₀n, hFh⟩ := hstep h hhs hhc
  -- norms
  have hd : eLpNorm (fun z => φ z - h z) pp volume ≤ ENNReal.ofReal (η / (2 * c + C₀ + 1)) := hhd
  have hdfin : eLpNorm (fun z => φ z - h z) pp volume ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
  have hh : eLpNorm h pp volume ≤ eLpNorm φ pp volume +
      eLpNorm (fun z => φ z - h z) pp volume := by
    have e : h = fun z => φ z - (φ z - h z) := by funext z; ring
    conv_lhs => rw [e]
    exact eLpNorm_sub_le hφ.meas.aestronglyMeasurable hdBM.meas.aestronglyMeasurable hpp1
  have hhfin : eLpNorm h pp volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hdfin⟩) hh
  have hgfin : eLpNorm g₀ pp volume ≠ ⊤ := by
    refine ne_top_of_le_ne_top hhfin (le_trans ?_ hg₀n)
    exact le_mul_of_one_le_left (zero_le) (by norm_num)
  -- real versions
  have rd : (eLpNorm (fun z => φ z - h z) pp volume).toReal ≤ η / (2 * c + C₀ + 1) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
    rwa [ENNReal.toReal_ofReal hη'.le] at this
  have rh : (eLpNorm h pp volume).toReal ≤ N + η / (2 * c + C₀ + 1) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, hdfin⟩) hh
    rw [ENNReal.toReal_add hfin hdfin] at this
    linarith
  have rg : 2 * (eLpNorm g₀ pp volume).toReal ≤ (eLpNorm h pp volume).toReal := by
    have := ENNReal.toReal_mono hhfin hg₀n
    rwa [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at this
  -- the estimate
  have hsplit : F φ = F (fun z => φ z - h z) + F h := by
    rw [hsub φ h C Bh hφ hhBM]; ring
  have e1 := hS _ _ hdBM hdfin
  have e2 := hS _ _ hg₀ hgfin
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hrat : η / (2 * c + C₀ + 1) * (2 * c + C₀ + 1) = η := by
    field_simp
  rw [hsplit]
  calc |F (fun z => φ z - h z) + F h| ≤ |F (fun z => φ z - h z)| + |F h| := abs_add_le _ _
    _ ≤ c * (η / (2 * c + C₀ + 1)) + (C₀ * (eLpNorm h pp volume).toReal +
          c * (eLpNorm g₀ pp volume).toReal) := by
        gcongr
        · exact e1.trans (mul_le_mul_of_nonneg_left rd hc)
        · exact hFh.trans (by linarith)
    _ ≤ c * (η / (2 * c + C₀ + 1)) + (C₀ + c / 2) * (N + η / (2 * c + C₀ + 1)) := by
        nlinarith [ENNReal.toReal_nonneg (a := eLpNorm g₀ pp volume)]
    _ ≤ (C₀ + c / 2) * N + η := by
        have : 0 ≤ η / (2 * c + C₀ + 1) := hη'.le
        nlinarith


/-- The iteration `c ↦ C₀ + c / 2` starting from an a priori bound. -/
theorem iterate_bound {p : ℝ} (hp : 1 ≤ p) (F : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (hsub : ∀ φ ψ C D, BM φ C → BM ψ D → F (fun z => φ z - ψ z) = F φ - F ψ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hstep : ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ g₀ B, BM g₀ B ∧ 2 * eLpNorm g₀ (ENNReal.ofReal p) volume ≤
          eLpNorm h (ENNReal.ofReal p) volume ∧
        |F h| ≤ C₀ * (eLpNorm h (ENNReal.ofReal p) volume).toReal + |F g₀|)
    {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ K * (eLpNorm φ (ENNReal.ofReal p) volume).toReal) :
    ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ (2 * C₀) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
  have hn : ∀ n : ℕ, ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ (2 * C₀ + K / 2 ^ n) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
    intro n
    induction n with
    | zero =>
      intro φ C hφ hfin
      refine (hS φ C hφ hfin).trans (mul_le_mul_of_nonneg_right (by simp; linarith)
        ENNReal.toReal_nonneg)
    | succ n ih =>
      intro φ C hφ hfin
      have := iterate_step hp F hsub hstep (by positivity) ih hC₀ φ C hφ hfin
      refine this.trans (le_of_eq ?_)
      congr 1
      rw [pow_succ]; ring
  intro φ C hφ hfin
  have ht : Tendsto (fun n : ℕ => (2 * C₀ + K / 2 ^ n) *
      (eLpNorm φ (ENNReal.ofReal p) volume).toReal) atTop
      (𝓝 ((2 * C₀ + 0) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal)) := by
    refine Tendsto.mul_const _ (tendsto_const_nhds.add ?_)
    have : Tendsto (fun n : ℕ => K * (1 / 2) ^ n) atTop (𝓝 (K * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul K
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [add_zero] at ht
  exact ge_of_tendsto' ht fun n => hn n φ C hφ hfin

end EthierKurtz.KE


-- ===== KEAN =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace EthierKurtz.KE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma D1u_shift (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    D1u (shiftf u y) = fun z => D1u u (z.1, z.2 + y) := by
  funext z
  unfold D1u shiftf
  exact fderiv_comp_add_right (f := fun x => u (z.1, x)) y

lemma D2u_shift (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    D2u (shiftf u y) = fun z => D2u u (z.1, z.2 + y) := by
  funext z
  unfold D2u shiftf
  have e : fderiv ℝ (fun x => u (z.1, x + y)) = fun x => fderiv ℝ (fun x => u (z.1, x)) (x + y) := by
    funext x; exact fderiv_comp_add_right (f := fun x => u (z.1, x)) y
  simp only [e]
  exact fderiv_comp_add_right (f := fderiv ℝ (fun x => u (z.1, x))) y

lemma continuous_shift (y : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1, z.2 + y)) := by fun_prop

lemma GoodFun.shift {u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hu : GoodFun u g B)
    (y : EuclideanSpace ℝ (Fin d)) : GoodFun (shiftf u y) (shiftf g y) B where
  cont := hu.cont.comp (continuous_shift y)
  smooth t := (hu.smooth t).comp (contDiff_id.add contDiff_const)
  cont1 := by rw [D1u_shift]; exact hu.cont1.comp (continuous_shift y)
  cont2 := by rw [D2u_shift]; exact hu.cont2.comp (continuous_shift y)
  bound z := by
    rw [D1u_shift, D2u_shift]
    exact hu.bound (z.1, z.2 + y)
  gmeas := hu.gmeas.comp (continuous_shift y).measurable
  gbound z := hu.gbound _
  gcont r := (hu.gcont r).comp (continuous_id.add continuous_const)
  pde x s t hst := hu.pde (x + y) s t hst


/-- The data produced by the Gaussian potential estimates form a `GoodFun`. -/
lemma goodFun_of_potential {u h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {lam M Bu B' Bh : ℝ}
    (ha₀ : Measurable a₀) (ha₀M : ∀ r, ‖a₀ r‖ ≤ M)
    (hhc : Continuous h) (hhB : ∀ z, |h z| ≤ Bh)
    (hu_c : Continuous u) (hu_s : ∀ t, ContDiff ℝ ∞ (fun x => u (t, x)))
    (hu1 : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fun x => u (z.1, x)) z.2))
    (hu2 : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2))
    (hB' : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun x => u (z.1, x)) z.2‖ ≤ B' ∧
          ‖fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2‖ ≤ B')
    (hU : ∀ z, |u z| ≤ Bu)
    (hpde : ∀ (x : EuclideanSpace ℝ (Fin d)) (s t : ℝ), s ≤ t →
          u (t, x) - u (s, x) = ∫ r in s..t,
            (lam * u (r, x) - diffusionOperator (fun _ => a₀ r) (fun _ => 0)
              (fun y => u (r, y)) x - h (r, x))) :
    GoodFun u (fun z => lam * u z - Lop (a₀ z.1) 0 (D1u u z) (D2u u z) - h z)
      (|lam| * Bu + Bu + B' + ((d : ℝ) ^ 2 / 2) * M * B' + Bh) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha₀M 0)
  have hBu : 0 ≤ Bu := (abs_nonneg _).trans (hU 0)
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0).1
  have hBh : 0 ≤ Bh := (abs_nonneg _).trans (hhB 0)
  have hd2 : 0 ≤ (d : ℝ) ^ 2 / 2 := by positivity
  have hLop : ∀ z, |Lop (a₀ z.1) 0 (D1u u z) (D2u u z)| ≤ ((d : ℝ) ^ 2 / 2) * M * B' := by
    intro z
    refine (abs_Lop_le _ _ _ _).trans ?_
    simp only [norm_zero, mul_zero, add_zero]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ha₀M _) hd2) (hB' z).2 (by positivity)
      (by positivity)
  refine ⟨hu_c, hu_s, hu1, hu2, fun z => ⟨?_, ?_, ?_⟩, ?_, fun z => ?_, fun r => ?_, ?_⟩
  · have := hU z; nlinarith [abs_nonneg lam, mul_nonneg (abs_nonneg lam) hBu, mul_nonneg hd2 hM,
      mul_nonneg (mul_nonneg hd2 hM) hB'0]
  · have := (hB' z).1
    show ‖D1u u z‖ ≤ _
    unfold D1u
    nlinarith [mul_nonneg (abs_nonneg lam) hBu, mul_nonneg (mul_nonneg hd2 hM) hB'0]
  · have := (hB' z).2
    show ‖D2u u z‖ ≤ _
    unfold D2u
    nlinarith [mul_nonneg (abs_nonneg lam) hBu, mul_nonneg (mul_nonneg hd2 hM) hB'0]
  · exact ((measurable_const.mul hu_c.measurable).sub (measurable_Lop (ha₀.comp measurable_fst)
      measurable_const hu1.measurable hu2.measurable)).sub hhc.measurable
  · have h1 := hU z
    have h2 := hLop z
    have h3 := hhB z
    calc |lam * u z - Lop (a₀ z.1) 0 (D1u u z) (D2u u z) - h z|
        ≤ |lam| * |u z| + |Lop (a₀ z.1) 0 (D1u u z) (D2u u z)| + |h z| := by
          rw [← abs_mul]
          exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ |lam| * Bu + ((d : ℝ) ^ 2 / 2) * M * B' + Bh := by
          gcongr
      _ ≤ _ := by nlinarith
  · have hc1 : Continuous (fun x => D1u u (r, x)) :=
      hu1.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun x => D2u u (r, x)) :=
      hu2.comp (continuous_const.prodMk continuous_id)
    have hcu : Continuous (fun x => u (r, x)) := hu_c.comp (continuous_const.prodMk continuous_id)
    have hch : Continuous (fun x => h (r, x)) := hhc.comp (continuous_const.prodMk continuous_id)
    have hL : Continuous (fun x => Lop (a₀ r) 0 (D1u u (r, x)) (D2u u (r, x))) :=
      continuous_Lop (A := fun _ => a₀ r) (v := fun _ => 0) continuous_const continuous_const hc1 hc2
    show Continuous (fun x => lam * u (r, x) - Lop (a₀ r) 0 (D1u u (r, x)) (D2u u (r, x)) - h (r, x))
    exact ((continuous_const.mul hcu).sub hL).sub hch
  · intro x s t hst
    rw [hpde x s t hst]
    congr 1; funext r
    rw [diffOp_eq (fun _ => a₀ r) (fun _ => 0)
      ((hu_s r).of_le (by exact_mod_cast ENat.LEInfty.out)) x]
    rfl


section
variable (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- The perturbation term `(L - L₀) u` evaluated at a spatial translate of `u`. -/
noncomputable def Kf (abar : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Lop (a (z.1.toNNReal, z.2) - abar z.1) (b (z.1.toNNReal, z.2)) (D1u u (z.1, z.2 + y))
    (D2u u (z.1, z.2 + y))

lemma measurable_Kf (ha : Measurable a) (hb : Measurable b)
    {abar : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (habar : Measurable abar)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h1 : Continuous (D1u u)) (h2 : Continuous (D2u u))
    (y : EuclideanSpace ℝ (Fin d)) : Measurable (Kf a b abar u y) := by
  have hz : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1.toNNReal, z.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  exact measurable_Lop ((ha.comp hz).sub (habar.comp measurable_fst)) (hb.comp hz)
    (h1.comp (continuous_shift y)).measurable (h2.comp (continuous_shift y)).measurable

lemma abs_Kf_le {M δ : ℝ} (hab : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {abar : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hosc : ∀ (r : ℝ) x, ‖a (r.toNNReal, x) - abar r‖ ≤ δ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    |Kf a b abar u y z| ≤ ((d : ℝ) ^ 2 / 2) * δ * ‖D2u u (z.1, z.2 + y)‖ +
      M * ‖D1u u (z.1, z.2 + y)‖ := by
  unfold Kf
  refine (abs_Lop_le _ _ _ _).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hosc _ _) (by positivity))
      (ContinuousLinearMap.opNorm_nonneg _)
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hab _).2 (ContinuousLinearMap.opNorm_nonneg (D1u u (z.1, z.2 + y)))

end

variable (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- The resolvent identity at a spatial translate: `Λ(h(·+y)) = E u(0,X₀+y) + Λ(K_y)`. -/
theorem lam_shift_identity (ha : Measurable a) (hb : Measurable b) {M : ℝ}
    (hab : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X) (hXc : ∀ w, Continuous (fun t => X t w))
    {abar : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (habar : Measurable abar)
    (habarM : ∀ r, ‖abar r‖ ≤ M)
    {u h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {lam B Bh : ℝ} (hlam : 0 < lam)
    (hu : GoodFun u (fun z => lam * u z - Lop (abar z.1) 0 (D1u u z) (D2u u z) - h z) B)
    (hh : BM h Bh) (y : EuclideanSpace ℝ (Fin d)) :
    Lam lam P X (shiftf h y) = ∫ w, u (0, X 0 w + y) ∂P + Lam lam P X (Kf a b abar u y) := by
  have hXm := hX.1
  have hR := resolvent_identity a b ha hb hab hX hXc (hu.shift y) hlam
  have hB : 0 ≤ B := (abs_nonneg _).trans (hu.gbound 0)
  have hM : 0 ≤ M := (norm_nonneg _).trans (habarM 0)
  have hKBM : BM (Kf a b abar u y) (((d : ℝ) ^ 2 / 2) * (2 * M) * B + M * B) := by
    refine ⟨measurable_Kf a b ha hb habar hu.cont1 hu.cont2 y, fun z => ?_⟩
    have hosc : ∀ (r : ℝ) x, ‖a (r.toNNReal, x) - abar r‖ ≤ 2 * M := fun r x =>
      (norm_sub_le _ _).trans (by linarith [(hab (r.toNNReal, x)).1, habarM r])
    refine (abs_Kf_le a b hab hosc u y z).trans ?_
    have h1 := (hu.bound (z.1, z.2 + y)).2.1
    have h2 := (hu.bound (z.1, z.2 + y)).2.2
    gcongr
  have hpt : ∀ r w, Phi a b X (shiftf u y)
      (shiftf (fun z => lam * u z - Lop (abar z.1) 0 (D1u u z) (D2u u z) - h z) y) lam r r r w =
      Real.exp (-(lam * r)) * (Kf a b abar u y (r, X r.toNNReal w) -
        shiftf h y (r, X r.toNNReal w)) := by
    intro r w
    rw [Phi_diag, D1u_shift, D2u_shift]
    unfold Kf shiftf
    simp only
    rw [← sub_zero (b (r.toNNReal, X r.toNNReal w)), ← Lop_sub]
    simp only [sub_zero]
    ring
  simp only [hpt] at hR
  have hL := Lam_sub (P := P) hlam hXm hKBM (hh.shift y)
  unfold Lam at hL ⊢
  simp only at hL
  rw [hL] at hR
  simp only [shiftf] at hR ⊢
  linarith


/-- The comparison function `g₀ = (d²/2) δ |D²u| + M |Du|`. -/
noncomputable def gzero (δ M : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((d : ℝ) ^ 2 / 2) * δ * ‖D2u u z‖ + M * ‖D1u u z‖

lemma gzero_BM {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) {u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {B : ℝ} (hu : GoodFun u g B) :
    BM (gzero δ M u) (((d : ℝ) ^ 2 / 2) * δ * B + M * B) := by
  refine ⟨?_, fun z => ?_⟩
  · unfold gzero
    exact ((measurable_const.mul hu.cont2.measurable.norm).add
      (measurable_const.mul hu.cont1.measurable.norm))
  · unfold gzero
    rw [abs_of_nonneg (by positivity)]
    have h1 := (hu.bound z).2.1
    have h2 := (hu.bound z).2.2
    gcongr

lemma gzero_nonneg {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : 0 ≤ gzero δ M u z := by
  unfold gzero; positivity

/-- The key inequality for the mollified functional. -/
theorem Ld_step (ha : Measurable a) (hb : Measurable b) {M : ℝ}
    (hab : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X) (hXc : ∀ w, Continuous (fun t => X t w))
    {abar : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (habar : Measurable abar)
    (habarM : ∀ r, ‖abar r‖ ≤ M) {δ : ℝ} (hosc : ∀ (r : ℝ) x, ‖a (r.toNNReal, x) - abar r‖ ≤ δ)
    {u h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {lam B Bh Bu : ℝ} (hlam : 0 < lam)
    (hu : GoodFun u (fun z => lam * u z - Lop (abar z.1) 0 (D1u u z) (D2u u z) - h z) B)
    (hh : BM h Bh) (hU : ∀ z, |u z| ≤ Bu)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Integrable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) :
    |Ld lam P X ρ h| ≤ Bu + Ld lam P X ρ (gzero δ M u) := by
  have hXm := hX.1
  have hB : 0 ≤ B := (abs_nonneg _).trans (hu.gbound 0)
  have hM : 0 ≤ M := (norm_nonneg _).trans (habarM 0)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hosc 0 0)
  have hg0 := gzero_BM hδ hM hu
  have hKBM : ∀ y, BM (Kf a b abar u y) (((d : ℝ) ^ 2 / 2) * δ * B + M * B) := by
    intro y
    refine ⟨measurable_Kf a b ha hb habar hu.cont1 hu.cont2 y, fun z => ?_⟩
    refine (abs_Kf_le a b hab hosc u y z).trans ?_
    have h1 := (hu.bound (z.1, z.2 + y)).2.1
    have h2 := (hu.bound (z.1, z.2 + y)).2.2
    gcongr
  have hy : ∀ y, |Lam lam P X (shiftf h y)| ≤ Bu + Lam lam P X (shiftf (gzero δ M u) y) := by
    intro y
    rw [lam_shift_identity a b ha hb hab hX hXc habar habarM hlam hu hh y]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := Bu) (Eventually.of_forall fun w => ?_)).trans
        (by simp)
      rw [Real.norm_eq_abs]; exact hU _
    · refine abs_Lam_le_Lam hlam hXm (hKBM y) (hg0.shift y) (fun z => ?_)
      exact abs_Kf_le a b hab hosc u y z
  unfold Ld
  have hI1 := Ld_integrable (P := P) hlam hXm hρ (hh)
  have hI2 := Ld_integrable (P := P) hlam hXm hρ hg0
  calc |∫ y, ρ y * Lam lam P X (shiftf h y)|
      ≤ ∫ y, |ρ y * Lam lam P X (shiftf h y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, (ρ y * Bu + ρ y * Lam lam P X (shiftf (gzero δ M u) y)) := by
        refine integral_mono hI1.abs ((hρ.mul_const Bu).add hI2) (fun y => ?_)
        simp only
        rw [abs_mul, abs_of_nonneg (hρ0 y), ← mul_add]
        exact mul_le_mul_of_nonneg_left (hy y) (hρ0 y)
    _ = Bu + ∫ y, ρ y * Lam lam P X (shiftf (gzero δ M u) y) := by
        rw [integral_add (hρ.mul_const Bu) hI2, integral_mul_const, hρ1, one_mul]


lemma gzero_Lp {δ M A1 A2 : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    {pp : ℝ≥0∞} (hp : 1 ≤ pp) {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : Continuous (D1u u)) (h2 : Continuous (D2u u)) {N : ℝ≥0∞}
    (hD1 : eLpNorm (D1u u) pp volume ≤ ENNReal.ofReal A1 * N)
    (hD2 : eLpNorm (D2u u) pp volume ≤ ENNReal.ofReal A2 * N)
    (hsum : ((d : ℝ) ^ 2 / 2) * δ * A2 + M * A1 ≤ 1 / 2) :
    2 * eLpNorm (gzero δ M u) pp volume ≤ N := by
  have e : gzero δ M u = (((d : ℝ) ^ 2 / 2) * δ) • (fun z => ‖D2u u z‖) +
      M • (fun z => ‖D1u u z‖) := by
    funext z; simp [gzero, smul_eq_mul]
  rw [e]
  have hn2 : Measurable (fun z => ‖D2u u z‖) := h2.measurable.norm
  have hn1 : Measurable (fun z => ‖D1u u z‖) := h1.measurable.norm
  have hm2 : AEStronglyMeasurable ((((d : ℝ) ^ 2 / 2) * δ) • (fun z => ‖D2u u z‖))
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
    hn2.aestronglyMeasurable.const_smul _
  have hm1 : AEStronglyMeasurable (M • (fun z => ‖D1u u z‖))
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
    hn1.aestronglyMeasurable.const_smul _
  have hle := eLpNorm_add_le hm2 hm1 hp
  have hnn2 : eLpNorm (fun z => ‖D2u u z‖) pp volume = eLpNorm (D2u u) pp volume :=
    eLpNorm_norm (D2u u)
  rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm, hnn2] at hle
  have hc : ‖((d : ℝ) ^ 2 / 2) * δ‖ₑ = ENNReal.ofReal (((d : ℝ) ^ 2 / 2) * δ) := by
    rw [Real.enorm_eq_ofReal (by positivity)]
  have hMe : ‖M‖ₑ = ENNReal.ofReal M := Real.enorm_eq_ofReal hM
  rw [hc, hMe] at hle
  calc 2 * eLpNorm _ pp volume
      ≤ 2 * (ENNReal.ofReal (((d : ℝ) ^ 2 / 2) * δ) * (ENNReal.ofReal A2 * N) +
          ENNReal.ofReal M * (ENNReal.ofReal A1 * N)) := by
        gcongr
        exact hle.trans (add_le_add (mul_le_mul_right hD2 _) (mul_le_mul_right hD1 _))
    _ = ENNReal.ofReal (2 * (((d : ℝ) ^ 2 / 2) * δ * A2 + M * A1)) * N := by
        have hc0 : (0:ℝ) ≤ ((d : ℝ) ^ 2 / 2) * δ := by positivity
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul hM,
          ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        simp
    _ ≤ ENNReal.ofReal 1 * N := by
        gcongr
        linarith
    _ = N := by simp

end EthierKurtz.KE


-- ===== KEFin =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace EthierKurtz.KE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

section
variable {lam : ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The extended-valued occupation functional of a nonnegative function. -/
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

/-- Passage to the limit along mollifiers for a lower semicontinuous function. -/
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

/-- Vitali–Carathéodory in `L^p` form: a bounded measurable function is dominated by a bounded
lower semicontinuous function of almost the same `L^p` norm. -/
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
  · -- domination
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
  · -- the norm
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

/-- The standard mollifier at scale `1/(n+1)`. -/
noncomputable def mollBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨((n : ℝ) + 1)⁻¹ / 2, ((n : ℝ) + 1)⁻¹, by positivity, by
    have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith⟩

/-- The normalized mollifier. -/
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

end EthierKurtz.KE


-- ===== KEMain =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace EthierKurtz.KE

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

/-- The Krylov estimate with explicit constants, assuming the Gaussian potential estimates at a
fixed `λ`. -/
theorem krylov_core [NeZero d] {c M ε p C₀ C₁ C₂ lam : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hsum : ((d : ℝ) ^ 2 / 2) * (2 * ε) * C₂ + M * (C₁ / Real.sqrt lam) ≤ 1 / 2)
    (hAN : ∀ a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      Measurable a₀ →
      (∀ t u v, inner ℝ (a₀ t u) v = inner ℝ u (a₀ t v)) →
      (∀ t (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a₀ t θ)) →
      (∀ t, ‖a₀ t‖ ≤ M) →
      ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        Continuous u ∧
        (∀ t, ContDiff ℝ ∞ (fun x => u (t, x))) ∧
        Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fun x => u (z.1, x)) z.2) ∧
        Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2) ∧
        (∃ B : ℝ, ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun x => u (z.1, x)) z.2‖ ≤ B ∧
          ‖fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2‖ ≤ B) ∧
        (∀ z, ENNReal.ofReal |u z| ≤
          ENNReal.ofReal C₀ * eLpNorm h (ENNReal.ofReal p) volume) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (s t : ℝ), s ≤ t →
          u (t, x) - u (s, x) = ∫ r in s..t,
            (lam * u (r, x) - diffusionOperator (fun _ => a₀ r) (fun _ => 0)
              (fun y => u (r, y)) x - h (r, x))) ∧
        eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => fderiv ℝ (fun x => u (z.1, x)) z.2)
          (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal p) volume ∧
        eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
            fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2)
          (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal p) volume)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hell : ∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a z θ))
    (hab : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (a₀ : ℝ≥0 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hosc0 : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), ‖a (t, x) - a₀ t‖ ≤ ε)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXc : ∀ w, Continuous (fun t => X t w))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {Bg : ℝ} (hg : BM g Bg)
    (hgfin : eLpNorm g (ENNReal.ofReal p) volume ≠ ⊤) :
    |Lam lam P X g| ≤ (2 * C₀) * (eLpNorm g (ENNReal.ofReal p) volume).toReal := by
  have hXm := hX.1
  have hp1 : (1 : ℝ) ≤ p := hp.le
  have hM : 0 ≤ M := (norm_nonneg _).trans (hab 0).1
  -- the frozen coefficient
  set abar : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun r => a (r.toNNReal, 0) with habar_def
  have habar : Measurable abar := ha.comp (measurable_real_toNNReal.prodMk measurable_const)
  have habarM : ∀ r, ‖abar r‖ ≤ M := fun r => (hab _).1
  have hosc : ∀ (r : ℝ) x, ‖a (r.toNNReal, x) - abar r‖ ≤ 2 * ε := by
    intro r x
    have h1 := hosc0 r.toNNReal x
    have h2 := hosc0 r.toNNReal 0
    calc ‖a (r.toNNReal, x) - abar r‖ = ‖(a (r.toNNReal, x) - a₀ r.toNNReal) -
          (a (r.toNNReal, 0) - a₀ r.toNNReal)‖ := by simp [habar_def]
      _ ≤ ‖a (r.toNNReal, x) - a₀ r.toNNReal‖ + ‖a (r.toNNReal, 0) - a₀ r.toNNReal‖ :=
          norm_sub_le _ _
      _ ≤ 2 * ε := by linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hosc0 0 0)
  -- the bound for every mollified functional
  have hLd : ∀ n : ℕ, ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |Ld lam P X (moll n) φ| ≤ (2 * C₀) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
    intro n
    obtain ⟨K, hK0, hK⟩ := Ld_bound_real (P := P) hp hlam hXm n (d := d)
    refine iterate_bound hp1 (Ld lam P X (moll n))
      (fun φ ψ C D hφ hψ => Ld_sub hlam hXm (moll_integrable n) hφ hψ) hC₀ ?_ hK0 hK
    intro h hh hhc
    obtain ⟨u, hu_c, hu_s, hu1, hu2, ⟨B', hB'⟩, hU, hpde, hD1, hD2⟩ :=
      hAN abar habar (fun t u v => hsym _ u v) (fun t θ => hell _ θ) habarM h hh hhc
    have hNfin : eLpNorm h (ENNReal.ofReal p) volume ≠ ⊤ :=
      (hh.continuous.memLp_of_hasCompactSupport hhc).eLpNorm_lt_top.ne
    obtain ⟨Bh, hBh⟩ := hh.continuous.bounded_above_of_compact_support hhc
    have hhBM : BM h Bh := ⟨hh.continuous.measurable, fun z => by
      simpa [Real.norm_eq_abs] using hBh z⟩
    set Bu := C₀ * (eLpNorm h (ENNReal.ofReal p) volume).toReal with hBu
    have hUr : ∀ z, |u z| ≤ Bu := by
      intro z
      have := hU z
      rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNfin),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀] at this
      exact this
    have hgood := goodFun_of_potential habar habarM hh.continuous (fun z => hhBM.bound z)
      hu_c hu_s hu1 hu2 hB' hUr hpde (lam := lam)
    have hstep := Ld_step a b ha hb hab hX hXc habar habarM hosc hlam hgood hhBM hUr
      (moll_integrable n) (moll_nonneg n) (moll_integral n)
    refine ⟨gzero (2 * ε) M u, _, gzero_BM (by linarith) hM hgood, ?_, ?_⟩
    · exact gzero_Lp (by linarith) hM (by positivity) hC₂ (ENNReal.one_le_ofReal.2 hp1) hgood.cont1
        hgood.cont2 hD1 hD2 (by linarith)
    · exact hstep.trans (add_le_add le_rfl (le_abs_self _))
  -- passage to the original functional
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη' : 0 < η / (2 * C₀ + 1) := by positivity
  obtain ⟨ψ, hψlsc, hψBM, hψ0, hgψ, hψn⟩ := exists_lsc_above hp1 hg hη'
  have hψfin : eLpNorm ψ (ENNReal.ofReal p) volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hgfin, ENNReal.ofReal_ne_top⟩) hψn
  have hψr : (eLpNorm ψ (ENNReal.ofReal p) volume).toReal ≤
      (eLpNorm g (ENNReal.ofReal p) volume).toReal + η / (2 * C₀ + 1) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hgfin, ENNReal.ofReal_ne_top⟩) hψn
    rwa [ENNReal.toReal_add hgfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη'.le] at this
  have hLamψ : Lam lam P X ψ ≤ (2 * C₀) * (eLpNorm ψ (ENNReal.ofReal p) volume).toReal :=
    Lam_le_of_Ld hlam hXm hψlsc hψBM hψ0 (fun n => moll_integrable n) (fun n => moll_nonneg n)
      (fun n => moll_integral n) (fun n => moll_support n)
      (fun n => (le_abs_self _).trans (hLd n ψ _ hψBM hψfin))
  have habs := abs_Lam_le_Lam (P := P) hlam hXm hg hψBM hgψ
  have hN0 : 0 ≤ (eLpNorm g (ENNReal.ofReal p) volume).toReal := ENNReal.toReal_nonneg
  calc |Lam lam P X g| ≤ (2 * C₀) * ((eLpNorm g (ENNReal.ofReal p) volume).toReal +
        η / (2 * C₀ + 1)) := habs.trans (hLamψ.trans (mul_le_mul_of_nonneg_left hψr (by linarith)))
    _ ≤ (2 * C₀) * (eLpNorm g (ENNReal.ofReal p) volume).toReal + η := by
        have : (2 * C₀) * (η / (2 * C₀ + 1)) ≤ η := by
          rw [mul_div_assoc']
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        nlinarith

end EthierKurtz.KE


-- ===== GMain =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace EthierKurtz.KE

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Uniqueness of the resolvent functional: two continuous-path solutions have the same
occupation functional on `L^p ∩ L^∞`. -/
theorem delta_zero [NeZero d] {c M ε p C₀ C₁ C₂ lam : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hsum : ((d : ℝ) ^ 2 / 2) * (2 * ε) * C₂ + M * (C₁ / Real.sqrt lam) ≤ 1 / 2)
    (hAN : ∀ a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      Measurable a₀ →
      (∀ t u v, inner ℝ (a₀ t u) v = inner ℝ u (a₀ t v)) →
      (∀ t (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a₀ t θ)) →
      (∀ t, ‖a₀ t‖ ≤ M) →
      ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        Continuous u ∧
        (∀ t, ContDiff ℝ ∞ (fun x => u (t, x))) ∧
        Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fun x => u (z.1, x)) z.2) ∧
        Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2) ∧
        (∃ B : ℝ, ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun x => u (z.1, x)) z.2‖ ≤ B ∧
          ‖fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2‖ ≤ B) ∧
        (∀ z, ENNReal.ofReal |u z| ≤
          ENNReal.ofReal C₀ * eLpNorm h (ENNReal.ofReal p) volume) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (s t : ℝ), s ≤ t →
          u (t, x) - u (s, x) = ∫ r in s..t,
            (lam * u (r, x) - diffusionOperator (fun _ => a₀ r) (fun _ => 0)
              (fun y => u (r, y)) x - h (r, x))) ∧
        eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => fderiv ℝ (fun x => u (z.1, x)) z.2)
          (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal p) volume ∧
        eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
            fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2)
          (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal p) volume)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hell : ∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a z θ))
    (hab : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (a₀ : ℝ≥0 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hosc0 : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), ‖a (t, x) - a₀ t‖ ≤ ε)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXc : ∀ w, Continuous (fun t => X t w))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hYc : ∀ w, Continuous (fun t => Y t w))
    (hY : SolvesTimeInhomogeneousDiffusion a b μ Q Y)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {Bg : ℝ} (hg : BM g Bg)
    (hgfin : eLpNorm g (ENNReal.ofReal p) volume ≠ ⊤) :
    Lam lam P X g = Lam lam Q Y g := by
  have hXm := hX.1
  have hYm := hY.1
  have hp1 : (1 : ℝ) ≤ p := hp.le
  have hM : 0 ≤ M := (norm_nonneg _).trans (hab 0).1
  set abar : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun r => a (r.toNNReal, 0) with habar_def
  have habar : Measurable abar := ha.comp (measurable_real_toNNReal.prodMk measurable_const)
  have habarM : ∀ r, ‖abar r‖ ≤ M := fun r => (hab _).1
  have hosc : ∀ (r : ℝ) x, ‖a (r.toNNReal, x) - abar r‖ ≤ 2 * ε := by
    intro r x
    have h1 := hosc0 r.toNNReal x
    have h2 := hosc0 r.toNNReal 0
    calc ‖a (r.toNNReal, x) - abar r‖ = ‖(a (r.toNNReal, x) - a₀ r.toNNReal) -
          (a (r.toNNReal, 0) - a₀ r.toNNReal)‖ := by simp [habar_def]
      _ ≤ ‖a (r.toNNReal, x) - a₀ r.toNNReal‖ + ‖a (r.toNNReal, 0) - a₀ r.toNNReal‖ :=
          norm_sub_le _ _
      _ ≤ 2 * ε := by linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hosc0 0 0)
  set F : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun φ => Lam lam P X φ - Lam lam Q Y φ
    with hF
  have hsub : ∀ φ ψ C D, BM φ C → BM ψ D → F (fun z => φ z - ψ z) = F φ - F ψ := by
    intro φ ψ C D hφ hψ
    simp only [hF]
    rw [Lam_sub hlam hXm hφ hψ, Lam_sub hlam hYm hφ hψ]; ring
  have hapr : ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ (4 * C₀) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
    intro φ C hφ hfin
    have h1 := krylov_core hp hlam hC₀ hC₁ hC₂ hsum hAN a b ha hb hsym hell hab a₀ hosc0 hXc hX
      hφ hfin
    have h2 := krylov_core hp hlam hC₀ hC₁ hC₂ hsum hAN a b ha hb hsym hell hab a₀ hosc0 hYc hY
      hφ hfin
    calc |F φ| ≤ |Lam lam P X φ| + |Lam lam Q Y φ| := abs_sub _ _
      _ ≤ _ := by linarith
  have hstep : ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ g₀ B, BM g₀ B ∧ 2 * eLpNorm g₀ (ENNReal.ofReal p) volume ≤
          eLpNorm h (ENNReal.ofReal p) volume ∧
        |F h| ≤ 0 * (eLpNorm h (ENNReal.ofReal p) volume).toReal + |F g₀| := by
    intro h hh hhc
    obtain ⟨u, hu_c, hu_s, hu1, hu2, ⟨B', hB'⟩, hU, hpde, hD1, hD2⟩ :=
      hAN abar habar (fun t u v => hsym _ u v) (fun t θ => hell _ θ) habarM h hh hhc
    have hNfin : eLpNorm h (ENNReal.ofReal p) volume ≠ ⊤ :=
      (hh.continuous.memLp_of_hasCompactSupport hhc).eLpNorm_lt_top.ne
    obtain ⟨Bh, hBh⟩ := hh.continuous.bounded_above_of_compact_support hhc
    have hhBM : BM h Bh := ⟨hh.continuous.measurable, fun z => by
      simpa [Real.norm_eq_abs] using hBh z⟩
    set Bu := C₀ * (eLpNorm h (ENNReal.ofReal p) volume).toReal with hBu
    have hUr : ∀ z, |u z| ≤ Bu := by
      intro z
      have := hU z
      rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNfin),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀] at this
      exact this
    have hgood := goodFun_of_potential habar habarM hh.continuous (fun z => hhBM.bound z)
      hu_c hu_s hu1 hu2 hB' hUr hpde (lam := lam)
    have hB : 0 ≤ (|lam| * Bu + Bu + B' + ((d : ℝ) ^ 2 / 2) * M * B' + Bh) :=
      (abs_nonneg _).trans (hgood.gbound 0)
    -- the perturbation term
    have hKBM : BM (Kf a b abar u 0) (((d : ℝ) ^ 2 / 2) * (2 * ε) *
        (|lam| * Bu + Bu + B' + ((d : ℝ) ^ 2 / 2) * M * B' + Bh) +
        M * (|lam| * Bu + Bu + B' + ((d : ℝ) ^ 2 / 2) * M * B' + Bh)) := by
      refine ⟨measurable_Kf a b ha hb habar hgood.cont1 hgood.cont2 0, fun z => ?_⟩
      refine (abs_Kf_le a b hab hosc u 0 z).trans ?_
      have h1 := (hgood.bound (z.1, z.2 + 0)).2.1
      have h2 := (hgood.bound (z.1, z.2 + 0)).2.2
      gcongr
    refine ⟨Kf a b abar u 0, _, hKBM, ?_, ?_⟩
    · have hg0 := gzero_Lp (by linarith) hM (by positivity) hC₂ (ENNReal.one_le_ofReal.2 hp1)
        hgood.cont1 hgood.cont2 hD1 hD2 (δ := 2 * ε) (by linarith)
      refine le_trans ?_ hg0
      gcongr 2 * ?_
      refine eLpNorm_mono fun z => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gzero_nonneg (by linarith) hM u z)]
      have := abs_Kf_le a b hab hosc u 0 z
      simpa [gzero] using this
    · have eX := lam_shift_identity a b ha hb hab hX hXc habar habarM hlam hgood hhBM 0
      have eY := lam_shift_identity a b ha hb hab hY hYc habar habarM hlam hgood hhBM 0
      have hsh : shiftf h 0 = h := by funext z; simp [shiftf]
      rw [hsh] at eX eY
      have hint : ∫ w, u (0, X 0 w + 0) ∂P = ∫ w, u (0, Y 0 w + 0) ∂Q := by
        simp only [add_zero]
        have hu0 : Continuous (fun x => u (0, x)) := hu_c.comp (continuous_const.prodMk
          continuous_id)
        have hX0 : AEMeasurable (X 0) P := (hXm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        have hY0 : AEMeasurable (Y 0) Q := (hYm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        rw [← integral_map hX0 hu0.aestronglyMeasurable,
          ← integral_map hY0 hu0.aestronglyMeasurable, hX.2.1, hY.2.1]
      simp only [hF, zero_mul, zero_add]
      rw [eX, eY, hint]
      ring_nf
      exact le_rfl
  have hfinal := iterate_bound hp1 F hsub le_rfl hstep (by positivity) hapr g Bg hg hgfin
  simp only [mul_zero, zero_mul] at hfinal
  have : F g = 0 := abs_nonpos_iff.1 hfinal
  simp only [hF] at this
  linarith

end EthierKurtz.KE


-- ===== GMarg =====


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.KE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma continuous_marg {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hXc : ∀ w, Continuous (fun t => X t w)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Continuous (fun t : ℝ => ∫ w, f (X t.toNNReal w) ∂P) := by
  refine continuous_of_dominated (bound := fun _ => B) (fun t => ?_) (fun t => ?_) ?_ ?_
  · exact (hf.measurable.comp (hXm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hB _
  · exact integrable_const B
  · exact Eventually.of_forall fun w => hf.comp ((hXc w).comp continuous_real_toNNReal)

lemma Lam_indicator {lam : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {s : ℝ} (hs : 0 ≤ s) :
    Lam lam P X (fun z => (Set.Ioc 0 s).indicator 1 z.1 * f z.2) =
      ∫ t in (0 : ℝ)..s, Real.exp (-(lam * t)) * ∫ w, f (X t.toNNReal w) ∂P := by
  unfold Lam
  have hin : ∀ w, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
      ((Set.Ioc 0 s).indicator 1 t * f (X t.toNNReal w)) =
      ∫ t in Set.Ioc 0 s, Real.exp (-(lam * t)) * f (X t.toNNReal w) := by
    intro w
    have e : (fun t => Real.exp (-(lam * t)) * ((Set.Ioc 0 s).indicator 1 t * f (X t.toNNReal w))) =
        (Set.Ioc 0 s).indicator (fun t => Real.exp (-(lam * t)) * f (X t.toNNReal w)) := by
      funext t
      by_cases ht : t ∈ Set.Ioc 0 s <;> simp [ht]
    rw [e, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self]
  simp_rw [hin]
  have hmeas : Measurable (fun q : Ω × ℝ => Real.exp (-(lam * q.2)) * f (X q.2.toNNReal q.1)) :=
    (Real.measurable_exp.comp ((measurable_const.mul measurable_snd).neg)).mul
      (hf.comp (hXm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))
  have hint : Integrable (Function.uncurry fun (w : Ω) (t : ℝ) =>
      Real.exp (-(lam * t)) * f (X t.toNNReal w)) (P.prod (volume.restrict (Set.Ioc 0 s))) := by
    have hg : Integrable (fun t : ℝ => Real.exp (-(lam * t))) (volume.restrict (Set.Ioc 0 s)) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    have hprod := (integrable_const (μ := P) B).mul_prod hg
    refine hprod.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _) (Real.exp_pos _).le
  rw [integral_integral_swap hint, intervalIntegral.integral_of_le hs]
  congr 1; funext t
  exact integral_const_mul _ _


variable {Ω' : Type*} [MeasurableSpace Ω']

/-- Equality of one-dimensional marginals against compactly supported continuous functions. -/
lemma marg_eq_cpt {lam p : ℝ} (hp : 0 < p) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hXc : ∀ w, Continuous (fun t => X t w))
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} (hYm : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hYc : ∀ w, Continuous (fun t => Y t w))
    (h0 : Measure.map (X 0) P = Measure.map (Y 0) Q)
    (hΔ : ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      Lam lam P X φ = Lam lam Q Y φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (t : ℝ≥0) : ∫ w, f (X t w) ∂P = ∫ w, f (Y t w) ∂Q := by
  obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hfc
  have hB' : ∀ x, |f x| ≤ B := fun x => by simpa [Real.norm_eq_abs] using hB x
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' 0)
  -- time zero
  have hX0 : AEMeasurable (X 0) P := (hXm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hY0 : AEMeasurable (Y 0) Q := (hYm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have e0 : ∫ w, f (X 0 w) ∂P = ∫ w, f (Y 0 w) ∂Q := by
    rw [← integral_map hX0 hf.aestronglyMeasurable, ← integral_map hY0 hf.aestronglyMeasurable, h0]
  set F : ℝ → ℝ := fun t => ∫ w, f (X t.toNNReal w) ∂P - ∫ w, f (Y t.toNNReal w) ∂Q with hF
  have hFc : Continuous F := (continuous_marg hXm hXc hf hB').sub (continuous_marg hYm hYc hf hB')
  have hGc : Continuous (fun t => Real.exp (-(lam * t)) * F t) := by fun_prop
  -- vanishing of the Laplace-type integrals
  have hG : ∀ s, 0 ≤ s → ∫ t in (0 : ℝ)..s, Real.exp (-(lam * t)) * F t = 0 := by
    intro s hs
    set φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => (Set.Ioc 0 s).indicator 1 z.1 * f z.2
      with hφ
    have hφBM : BM φ B := by
      refine ⟨(measurable_const.indicator measurableSet_Ioc).comp measurable_fst |>.mul
        (hf.measurable.comp measurable_snd), fun z => ?_⟩
      simp only [hφ]
      by_cases hz : z.1 ∈ Set.Ioc 0 s <;> simp [hz, hB', hB0]
    have hφfin : eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ := by
      have htop : MemLp φ ⊤ volume := memLp_top_of_bound hφBM.meas.aestronglyMeasurable B
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hφBM.bound z)
      have hsupp : ∀ z, z ∉ Set.Ioc 0 s ×ˢ tsupport f → φ z = 0 := by
        intro z hz
        simp only [Set.mem_prod, not_and_or] at hz
        rcases hz with hz | hz
        · simp [hφ, hz]
        · simp [hφ, image_eq_zero_of_notMem_tsupport hz]
      have hvol : volume (Set.Ioc (0 : ℝ) s ×ˢ tsupport f) ≠ ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_ne_top (by simp) hfc.isCompact.measure_lt_top.ne
      exact (htop.mono_exponent_of_measure_support_ne_top hsupp hvol le_top).eLpNorm_lt_top.ne
    have := hΔ φ B hφBM hφfin
    rw [hφ, Lam_indicator hXm hf.measurable hB' hs, Lam_indicator hYm hf.measurable hB' hs] at this
    have hi1 : IntervalIntegrable (fun t => Real.exp (-(lam * t)) * ∫ w, f (X t.toNNReal w) ∂P)
        volume 0 s := ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-(lam * t)))).mul
          (continuous_marg hXm hXc hf hB')).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => Real.exp (-(lam * t)) * ∫ w, f (Y t.toNNReal w) ∂Q)
        volume 0 s := ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-(lam * t)))).mul
          (continuous_marg hYm hYc hf hB')).intervalIntegrable _ _
    have e : (fun t => Real.exp (-(lam * t)) * F t) = fun t =>
        Real.exp (-(lam * t)) * ∫ w, f (X t.toNNReal w) ∂P -
          Real.exp (-(lam * t)) * ∫ w, f (Y t.toNNReal w) ∂Q := by
      funext t; simp only [hF]; ring
    rw [e, intervalIntegral.integral_sub hi1 hi2, this, sub_self]
  -- differentiate
  have hFz : ∀ t : ℝ, 0 < t → F t = 0 := by
    intro t ht
    have hd := intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 t)
      (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt
    have hev : (fun u => ∫ x in (0 : ℝ)..u, Real.exp (-(lam * x)) * F x) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact hG u (le_of_lt hu)
    have hd0 : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, Real.exp (-(lam * x)) * F x) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    have := hd.unique hd0
    exact (mul_eq_zero.1 this).resolve_left (Real.exp_pos _).ne'
  rcases eq_or_ne t 0 with rfl | ht
  · exact e0
  · have htpos : (0 : ℝ) < t := by positivity
    have := hFz t htpos
    simp only [hF, Real.toNNReal_coe] at this
    linarith


lemma tendsto_cut_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable Z) (f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ w, f (Z w) * cut n (Z w) ∂P) atTop (𝓝 (∫ w, f (Z w) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun w => ?_)
    (Eventually.of_forall fun w => ?_)
  · exact ((f.continuous.mul (contDiff_cut n).continuous).measurable.comp hZ).aestronglyMeasurable
  · rw [norm_mul]
    calc ‖f (Z w)‖ * ‖cut n (Z w)‖ ≤ ‖f‖ * 1 := by
          gcongr
          · exact f.norm_coe_le_norm _
          · rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg n _)]; exact cut_le_one n _
      _ = ‖f‖ := mul_one _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [cut_eventually_eq (Z w)] with n hn
    rw [hn.eq_of_nhds, mul_one]

lemma map_eq_of_cpt {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {Z : Ω → EuclideanSpace ℝ (Fin d)} {W : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : Measurable Z) (hW : Measurable W)
    (h : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
      ∫ w, f (Z w) ∂P = ∫ w, f (W w) ∂Q) :
    Measure.map Z P = Measure.map W Q := by
  have : IsProbabilityMeasure (Measure.map Z P) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have : IsProbabilityMeasure (Measure.map W Q) := Measure.isProbabilityMeasure_map hW.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hW.aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique (tendsto_cut_integral (P := P) hZ f) ?_
  refine (tendsto_cut_integral (P := Q) hW f).congr fun n => ?_
  exact (h (fun x => f x * cut n x) (f.continuous.mul (contDiff_cut n).continuous)
    (hasCompactSupport_cut n).mul_left).symm

end EthierKurtz.KE


-- ===== final =====

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal

theorem solution (d : ℕ) [NeZero d] (c M : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      Measurable a → Measurable b →
      (∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v)) →
      (∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a z θ)) →
      (∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) →
      (∃ a₀ : ℝ≥0 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        Measurable a₀ ∧ ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), ‖a (t, x) - a₀ t‖ ≤ ε) →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
      ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ P : Measure Ω, IsProbabilityMeasure P →
          ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) →
            EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X →
            ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
              letI : MeasurableSpace Ω' := m'
              ∀ Q : Measure Ω', IsProbabilityMeasure Q →
                ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                  (∀ w, Continuous (fun t => Y t w)) →
                  EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ Q Y →
                  ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q := by
  obtain ⟨p, hp, C₁, C₂, hC₁, hC₂, hAN⟩ := EthierKurtz.gaussian_potential_estimates d c M hc
  set lam : ℝ := max 1 (16 * M ^ 2 * C₁ ^ 2) with hlam_def
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlam0 : 0 < lam := by linarith
  obtain ⟨C₀, hC₀, hAN'⟩ := hAN lam hlam1
  set ε : ℝ := 1 / (4 * ((d : ℝ) ^ 2 * C₂ + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hp1 : 1 < p := by
    have : (1 : ℝ) ≤ ((d : ℝ) + 2) / 2 := by
      rw [le_div_iff₀ (by norm_num)]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    linarith
  refine ⟨ε, hε, ?_⟩
  intro a b ha hb hsym hell hab ⟨a₀, _ha₀m, hosc0⟩ μ _hμ Ω m
  letI : MeasurableSpace Ω := m
  intro P hP X hXc hX Ω' m'
  letI : MeasurableSpace Ω' := m'
  intro Q hQ Y hYc hY t
  have hM : 0 ≤ M := (norm_nonneg _).trans (hab 0).1
  have hsum : ((d : ℝ) ^ 2 / 2) * (2 * ε) * C₂ + M * (C₁ / Real.sqrt lam) ≤ 1 / 2 := by
    have h1 : ((d : ℝ) ^ 2 / 2) * (2 * ε) * C₂ ≤ 1 / 4 := by
      have hD : 0 ≤ (d : ℝ) ^ 2 * C₂ := by positivity
      have e : ((d : ℝ) ^ 2 / 2) * (2 * ε) * C₂ = (d : ℝ) ^ 2 * C₂ / (4 * ((d : ℝ) ^ 2 * C₂ + 1)) := by
        rw [hε_def]; field_simp
      rw [e, div_le_iff₀ (by positivity)]
      linarith
    have h2 : M * (C₁ / Real.sqrt lam) ≤ 1 / 4 := by
      have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam0
      have h4 : 4 * (M * C₁) ≤ Real.sqrt lam := by
        have : 4 * (M * C₁) = Real.sqrt ((4 * (M * C₁)) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
        rw [this]
        exact Real.sqrt_le_sqrt (by rw [hlam_def]; refine le_trans (le_of_eq (by ring)) (le_max_right _ _))
      rw [← mul_div_assoc, div_le_iff₀ hs]
      linarith
    linarith
  have hΔ : ∀ φ C, EthierKurtz.KE.BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      EthierKurtz.KE.Lam lam P X φ = EthierKurtz.KE.Lam lam Q Y φ := fun φ C hφ hfin =>
    EthierKurtz.KE.delta_zero hp1 hlam0 hC₀ hC₁ hC₂ hsum hAN' a b ha hb hsym hell hab a₀ hosc0
      hXc hX hYc hY hφ hfin
  have h0 : Measure.map (X 0) P = Measure.map (Y 0) Q := by rw [hX.2.1, hY.2.1]
  have hXm := hX.1
  have hYm := hY.1
  exact EthierKurtz.KE.map_eq_of_cpt (hXm.comp (measurable_const.prodMk measurable_id))
    (hYm.comp (measurable_const.prodMk measurable_id)) fun f hf hfc =>
      EthierKurtz.KE.marg_eq_cpt (by linarith) hXm hXc hYm hYc h0 hΔ hf hfc t
