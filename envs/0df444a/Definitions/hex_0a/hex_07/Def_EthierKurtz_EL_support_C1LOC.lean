-- Prove2me | Definitions.hex_0a.hex_07.Def_EthierKurtz_EL_support_C1LOC
-- name    : EthierKurtz_EL_support_C1LOC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:02:58.095791+00:00
-- url     : https://prove2.me/theorems/0a07df8a-7a60-4c66-9e17-d8509a90317b
-- title:
--   Support library for localization: Lyapunov estimates and local patching data
-- statement:
--   Support library for the localization theorem for time-inhomogeneous diffusion martingale problems (Ethier–Kurtz, Chapter 4, Theorem 6.3).
--
--   It collects two groups of auxiliary objects with their basic properties.
--
--   1. **Lyapunov estimates.** For the Lyapunov function $V(x)=1+|x|^2$ and coefficients with $\|a(t,x)\|\le K(1+|x|^2)$ and $x\cdot b(t,x)\le K(1+|x|^2)$, the generator satisfies $G_tV\le (d+2)K\,V$. The library proves the corresponding supermartingale and maximal-inequality bounds for solutions of the martingale problem.
--   2. **Local patching data.** These are the objects used to restart a local solution: the continuous extension $\operatorname{ext}\zeta$ of a uniformly continuous rational path $\zeta$, the shifted continuation $W_c(v,x,\zeta)(u)=x+\operatorname{ext}\zeta(u-v)-\operatorname{ext}\zeta(0)$, the kernel property `GK` (a kernel $\kappa$ is the conditional law of the path of a local solution given its initial point), and the grid exit rule `rule` for a ball $B(c,r)$, with its measurability and displacement properties.
--
--   **Formalization Note.** This file is a support library: besides definitions it contains the lemmas needed downstream, because the full development exceeds the size limit for a single proof file.
-- source:
--   Ethier–Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 4, Section 6, Theorem 6.3 (existence by localization) and Chapter 5, Section 3 (Lyapunov non-explosion); Stroock–Varadhan, Multidimensional Diffusion Processes (1979), Chapter 10.

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion
import Theorems.hex_a6.hex_ba.Thm_FunctionalInequalities_Analysis_le_mul_exp_of_le_add_integral_readable
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.C1
variable {d : ℕ}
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
  have h1 : ∀ v, (fun y => fderiv ℝ (fun z => ψ (f z)) y v) =
      fun y => deriv ψ (f y) * fderiv ℝ f y v := by
    intro v; funext y; exact fderiv_comp_apply hψd hfd y v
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
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.C1
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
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
noncomputable def Gf
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffusionOperator (fun y => a (z.1, y)) (fun y => b (z.1, y)) f z.2
lemma PI_Gf_eq
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (s t : ℝ≥0) (w : Ω) :
    PI (Gf a b f) X s t w = ∫ u in (s : ℝ)..(t : ℝ),
      diffusionOperator (fun x => a (u.toNNReal, x)) (fun x => b (u.toNNReal, x)) f
        (X u.toNNReal w) := rfl
lemma measurable_eval' {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (τ : ℝ≥0) : Measurable (X τ) := by
  have : X τ = (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun w => (τ, w)) := rfl
  rw [this]; exact hX.comp (measurable_const.prodMk measurable_id)
end EthierKurtz.C1
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.C1
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
lemma abs_integral_le_of_abs_le (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ} {C : ℝ}
    (h : ∀ w, |g w| ≤ C) : |∫ w, g w ∂P| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (C := C)
    (ae_of_all _ fun w => (Real.norm_eq_abs (g w)).symm ▸ h w)
  simpa using this
section moments
variable (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
include hX in
lemma ii_path {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) {T : ℝ≥0} {M : ℝ}
    (hbd : ∀ u : ℝ≥0, u ≤ T → ∀ x, |φ (u, x)| ≤ M) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (w : Ω) : IntervalIntegrable (fun u : ℝ => φ (u.toNNReal, X u.toNNReal w)) volume s t := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst']
  refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne ?_ ?_
  · exact ((measurable_path hX.1 hφ).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun u hu => ?_
    rw [Real.norm_eq_abs]
    exact hbd _ (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (by exact_mod_cast htT))) _
omit [MeasurableSpace Ω] in
lemma ii_of_meas_bound {s t C : ℝ} (hst : s ≤ t) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ u ∈ Set.Icc s t, |g u| ≤ C) : IntervalIntegrable g volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  refine Measure.integrableOn_of_bounded (M := C) measure_Icc_lt_top.ne
    hg.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact ae_of_all _ fun u hu => (Real.norm_eq_abs _).symm ▸ hb u hu
lemma measurable_iint {h : ℝ → Ω → ℝ} (hm : Measurable (fun p : ℝ × Ω => h p.1 p.2))
    (a c : ℝ) : Measurable (fun w => ∫ u in a..c, h u w) := by
  have hsm : StronglyMeasurable (Function.uncurry h) := hm.stronglyMeasurable
  simp only [intervalIntegral]
  exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc a c))).measurable).sub
    ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc c a))).measurable)
end moments
end EthierKurtz.C1
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace EthierKurtz.C1
noncomputable def phiR (R : ℝ) (s : ℝ) : ℝ := 1 - Real.smoothTransition ((s - R) / R)
noncomputable def psiR (R : ℝ) (v : ℝ) : ℝ := ∫ s in (0 : ℝ)..v, phiR R s
variable {R : ℝ}
lemma phiR_contDiff : ContDiff ℝ ∞ (phiR R) := by
  unfold phiR
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))
lemma phiR_continuous : Continuous (phiR R) := phiR_contDiff.continuous
lemma phiR_nonneg (s : ℝ) : 0 ≤ phiR R s := by
  unfold phiR; linarith [Real.smoothTransition.le_one ((s - R) / R)]
lemma phiR_le_one (s : ℝ) : phiR R s ≤ 1 := by
  unfold phiR; linarith [Real.smoothTransition.nonneg ((s - R) / R)]
lemma phiR_antitone (hR : 0 < R) : Antitone (phiR R) := by
  intro x y hxy
  unfold phiR
  have : (x - R) / R ≤ (y - R) / R := div_le_div_of_nonneg_right (by linarith) hR.le
  linarith [Real.smoothTransition.monotone this]
lemma phiR_eq_one (hR : 0 < R) {s : ℝ} (hs : s ≤ R) : phiR R s = 1 := by
  unfold phiR
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le)]
  ring
lemma phiR_eq_zero (hR : 0 < R) {s : ℝ} (hs : 2 * R ≤ s) : phiR R s = 0 := by
  unfold phiR
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hR]; linarith)]
  ring
lemma psiR_hasDerivAt (v : ℝ) : HasDerivAt (psiR R) (phiR R v) v :=
  (phiR_continuous.integral_hasStrictDerivAt 0 v).hasDerivAt
lemma psiR_deriv : deriv (psiR R) = phiR R := by
  funext v; exact (psiR_hasDerivAt v).deriv
lemma psiR_differentiable : Differentiable ℝ (psiR R) := fun v =>
  (psiR_hasDerivAt v).differentiableAt
lemma psiR_contDiff : ContDiff ℝ ∞ (psiR R) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨psiR_differentiable, by rw [psiR_deriv]; exact phiR_contDiff⟩
lemma psiR_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ psiR R v :=
  intervalIntegral.integral_nonneg hv fun s _ => phiR_nonneg s
lemma psiR_le {v : ℝ} (hv : 0 ≤ v) : psiR R v ≤ v := by
  unfold psiR
  calc (∫ s in (0 : ℝ)..v, phiR R s) ≤ ∫ s in (0 : ℝ)..v, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hv (phiR_continuous.intervalIntegrable _ _)
          intervalIntegrable_const fun s _ => phiR_le_one s
    _ = v := by simp
lemma psiR_ge_min (hR : 0 < R) {v : ℝ} (hv : 0 ≤ v) : min v R ≤ psiR R v := by
  unfold psiR
  rcases le_total v R with h | h
  · rw [min_eq_left h]
    have : (∫ s in (0 : ℝ)..v, phiR R s) = ∫ s in (0 : ℝ)..v, (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le hv] at hs; exact phiR_eq_one hR (hs.2.trans h)
    rw [this]; simp
  · rw [min_eq_right h]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := R)
      (phiR_continuous.intervalIntegrable _ _) (phiR_continuous.intervalIntegrable _ _)]
    have h1 : (∫ s in (0 : ℝ)..R, phiR R s) = R := by
      have : (∫ s in (0 : ℝ)..R, phiR R s) = ∫ s in (0 : ℝ)..R, (1 : ℝ) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le hR.le] at hs; exact phiR_eq_one hR hs.2
      rw [this]; simp
    have h2 : 0 ≤ ∫ s in R..v, phiR R s :=
      intervalIntegral.integral_nonneg h fun s _ => phiR_nonneg s
    linarith
lemma phiR_mul_le_psiR (hR : 0 < R) {v : ℝ} (hv : 0 ≤ v) : phiR R v * v ≤ psiR R v := by
  unfold psiR
  calc phiR R v * v = ∫ s in (0 : ℝ)..v, phiR R v := by simp [mul_comm]
    _ ≤ ∫ s in (0 : ℝ)..v, phiR R s :=
        intervalIntegral.integral_mono_on hv intervalIntegrable_const
          (phiR_continuous.intervalIntegrable _ _) fun s hs => phiR_antitone hR hs.2
lemma psiR_const (hR : 0 < R) {v : ℝ} (hv : 2 * R ≤ v) : psiR R v = psiR R (2 * R) := by
  unfold psiR
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2 * R)
    (phiR_continuous.intervalIntegrable _ _) (phiR_continuous.intervalIntegrable _ _)]
  have : (∫ s in (2 * R)..v, phiR R s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      rw [Set.uIcc_of_le hv] at hs; exact phiR_eq_zero hR hs.1]
    simp
  rw [this, add_zero]
variable {d : ℕ}
noncomputable def Vf (x : EuclideanSpace ℝ (Fin d)) : ℝ := 1 + ‖x‖ ^ 2
lemma Vf_hasFDerivAt (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (Vf (d := d)) (2 • innerSL ℝ x) x :=
  (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
lemma fderiv_Vf (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (Vf (d := d)) x v = 2 * inner ℝ x v := by
  rw [(Vf_hasFDerivAt x).fderiv]; simp
lemma fderiv2_Vf' (x v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => 2 * inner ℝ y v) x w = 2 * inner ℝ v w := by
  have : (fun y : EuclideanSpace ℝ (Fin d) => 2 * inner ℝ y v) = fun y => (2 • innerSL ℝ v) y := by
    funext y; simp [real_inner_comm]
  rw [this, ContinuousLinearMap.fderiv]; simp
lemma Vf_contDiff : ContDiff ℝ ∞ (Vf (d := d)) := by
  unfold Vf; exact contDiff_const.add (contDiff_norm_sq ℝ)
lemma Vf_pos (x : EuclideanSpace ℝ (Fin d)) : 0 < Vf x := by unfold Vf; positivity
lemma inner_single_single (i j : Fin d) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single_apply, eq_comm]
lemma gen_Vf (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionOperator a b Vf x =
      (∑ i : Fin d, (a x (EuclideanSpace.single i 1)) i) + 2 * inner ℝ x (b x) := by
  unfold diffusionOperator
  simp only [fderiv_Vf]
  simp only [fderiv2_Vf', inner_single_single]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single i]
  · simp only [if_true]; ring
  · intro j _ hj; simp [hj]
  · simp
lemma sum_single_eq (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [PiLp.single_apply, Ne.symm hj]
  · simp
lemma inner_eq_sum (u v : EuclideanSpace ℝ (Fin d)) : inner ℝ u v = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]
lemma carre_Vf (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    carre a Vf x = 4 * inner ℝ x (a x x) := by
  unfold carre
  simp only [fderiv_Vf, EuclideanSpace.inner_single_right, one_mul]
  conv_rhs => rw [show a x x = a x (∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ)) from by
    rw [← sum_single_eq]]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, inner_eq_sum, conj_trivial]
  rw [Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  ring
noncomputable def lyapF (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  psiR R (Vf x) - psiR R (2 * R)
lemma lyapF_contDiff : ContDiff ℝ ∞ (lyapF (d := d) R) := by
  unfold lyapF; exact (psiR_contDiff.comp Vf_contDiff).sub contDiff_const
lemma lyapF_hasCompactSupport (hR : 0 < R) : HasCompactSupport (lyapF (d := d) R) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (2 * R)))
  intro x hx
  unfold lyapF
  rw [psiR_const hR, sub_self]
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  unfold Vf
  have h1 : Real.sqrt (2 * R) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.le 2
  rw [Real.sq_sqrt (by linarith)] at h1
  linarith
lemma gen_lyapF_le (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hnonneg : ∀ y u, 0 ≤ inner ℝ u (a y u)) {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ y, ‖a y‖ ≤ K * (1 + ‖y‖ ^ 2) ∧ inner ℝ y (b y) ≤ K * (1 + ‖y‖ ^ 2))
    (x : EuclideanSpace ℝ (Fin d)) :
    diffusionOperator a b (lyapF R) x ≤ (d + 2) * K * psiR R (Vf x) := by
  have hψ : ContDiff ℝ 2 (fun v => psiR R v - psiR R (2 * R)) :=
    (psiR_contDiff.sub contDiff_const).of_le ENat.LEInfty.out
  have hd1 : deriv (fun v => psiR R v - psiR R (2 * R)) = phiR R := by
    funext v; rw [deriv_sub_const, psiR_deriv]
  have e := diffusionOperator_comp a b (Vf_contDiff.of_le ENat.LEInfty.out) hψ x
  have hF : (fun z => psiR R (Vf z) - psiR R (2 * R)) = lyapF (d := d) R := rfl
  rw [hF] at e
  rw [e, hd1, gen_Vf, carre_Vf]
  have hcar : 0 ≤ 4 * inner ℝ x (a x x) := by have := hnonneg x x; positivity
  have hdd : deriv (phiR R) (Vf x) ≤ 0 := (phiR_antitone hR).deriv_nonpos
  have h2 : (1 / 2) * deriv (phiR R) (Vf x) * (4 * inner ℝ x (a x x)) ≤ 0 := by
    have : (1 / 2 : ℝ) * deriv (phiR R) (Vf x) ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg this hcar
  have htr : (∑ i : Fin d, (a x (EuclideanSpace.single i 1)) i) ≤ d * (K * Vf x) := by
    calc (∑ i : Fin d, (a x (EuclideanSpace.single i 1)) i) ≤ ∑ _i : Fin d, ‖a x‖ :=
          Finset.sum_le_sum fun i _ => (le_abs_self _).trans (coord_le _ i i)
      _ = d * ‖a x‖ := by simp
      _ ≤ d * (K * Vf x) := mul_le_mul_of_nonneg_left (hgr x).1 (Nat.cast_nonneg _)
  have hGV : (∑ i : Fin d, (a x (EuclideanSpace.single i 1)) i) + 2 * inner ℝ x (b x) ≤
      (d + 2) * K * Vf x := by
    have := (hgr x).2
    unfold Vf at htr ⊢
    nlinarith
  have hphi0 := phiR_nonneg (R := R) (Vf x)
  have hpsi := phiR_mul_le_psiR hR (Vf_pos x).le
  have h1 : phiR R (Vf x) * ((∑ i : Fin d, (a x (EuclideanSpace.single i 1)) i) +
      2 * inner ℝ x (b x)) ≤ (d + 2) * K * psiR R (Vf x) := by
    calc _ ≤ phiR R (Vf x) * ((d + 2) * K * Vf x) := mul_le_mul_of_nonneg_left hGV hphi0
      _ = (d + 2) * K * (phiR R (Vf x) * Vf x) := by ring
      _ ≤ (d + 2) * K * psiR R (Vf x) := mul_le_mul_of_nonneg_left hpsi (by positivity)
  linarith
end EthierKurtz.C1
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.C1
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
lemma fubini_eq (P : Measure Ω) [IsFiniteMeasure P] {h : ℝ → Ω → ℝ}
    (hm : Measurable (fun p : ℝ × Ω => h p.1 p.2)) {C0 : ℝ} (hb : ∀ u w, |h u w| ≤ C0)
    {s t : ℝ} (hst : s ≤ t) :
    ∫ w, (∫ u in s..t, h u w) ∂P = ∫ u in s..t, (∫ w, h u w ∂P) := by
  simp_rw [intervalIntegral.integral_of_le hst]
  have hint : Integrable (Function.uncurry (fun (w : Ω) (u : ℝ) => h u w))
      (P.prod (volume.restrict (Set.Ioc s t))) := by
    refine Integrable.of_bound ?_ C0 (ae_of_all _ fun p => ?_)
    · exact (hm.comp measurable_swap).aestronglyMeasurable
    · exact (Real.norm_eq_abs _).symm ▸ hb p.2 p.1
  exact integral_integral_swap hint
lemma measurable_hist {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) {n : ℕ} (r : Fin n → ℝ≥0)
    (h : Fin n → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Measurable (fun w => ∏ i, h i (X (r i) w)) :=
  Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp (measurable_eval' hXm (r i))
lemma abs_hist_le (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {n : ℕ} (r : Fin n → ℝ≥0)
    (h : Fin n → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (w : Ω) :
    |∏ i, h i (X (r i) w)| ≤ ∏ i, ‖h i‖ := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
    (Real.norm_eq_abs _).symm ▸ (h i).norm_coe_le_norm _
lemma psiV_bound {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ psiR R (Vf x) ∧ psiR R (Vf x) ≤ 2 * R := by
  refine ⟨psiR_nonneg (Vf_pos x).le, ?_⟩
  rcases le_total (Vf x) (2 * R) with h | h
  · exact (psiR_le (Vf_pos x).le).trans h
  · rw [psiR_const hR h]; exact psiR_le (by linarith)
section super
variable (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
lemma meas_section {F : ℝ × Ω → ℝ} (hF : Measurable F) (w : Ω) :
    Measurable (fun u : ℝ => F (u, w)) :=
  hF.comp (measurable_id'.prodMk measurable_const)
lemma super_A2 (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (P : Measure Ω) [IsProbabilityMeasure P]
    {L : EuclideanSpace ℝ (Fin d) → ℝ} (hLm : Measurable L) {BL : ℝ} (hLb : ∀ x, |L x| ≤ BL)
    (C : ℝ) {Hf : Ω → ℝ} (hHm : Measurable Hf) {BH : ℝ} (hHb : ∀ w, |Hf w| ≤ BH)
    (s : ℝ≥0) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ w, (∫ u in (s : ℝ)..((s + σ.toNNReal : ℝ≥0) : ℝ), C * L (X u.toNNReal w)) * Hf w ∂P =
      C * ∫ τ in Set.Ioc (0 : ℝ) σ, (∫ w, L (X (s + τ.toNNReal) w) * Hf w ∂P) := by
  have hpath2 : Measurable (fun p : ℝ × Ω => L (X p.1.toNNReal p.2)) :=
    measurable_path hXm (φ := fun z => L z.2) (hLm.comp measurable_snd)
  have e2 : (fun w => (∫ u in (s : ℝ)..((s + σ.toNNReal : ℝ≥0) : ℝ), C * L (X u.toNNReal w)) *
      Hf w) = fun w => ∫ u in (s : ℝ)..((s + σ.toNNReal : ℝ≥0) : ℝ),
        C * (L (X u.toNNReal w) * Hf w) := by
    funext w; rw [← intervalIntegral.integral_mul_const]; congr 1; funext u; ring
  have hle : (s : ℝ) ≤ ((s + σ.toNNReal : ℝ≥0) : ℝ) := by
    exact_mod_cast le_add_of_nonneg_right zero_le
  rw [e2, fubini_eq P (h := fun u w => C * (L (X u.toNNReal w) * Hf w))
    (measurable_const.mul (hpath2.mul (hHm.comp measurable_snd))) (C0 := |C| * (BL * BH))
    (fun u w => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hLb _) (hHb w) (abs_nonneg _)
        ((abs_nonneg _).trans (hLb 0))) (abs_nonneg _)) hle]
  simp_rw [integral_const_mul]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have ht'' : ((s + σ.toNNReal : ℝ≥0) : ℝ) = s + σ := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hσ]
  rw [ht'']
  have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := σ)
    (fun u : ℝ => ∫ w, L (X u.toNNReal w) * Hf w ∂P) (s : ℝ)
  rw [add_zero] at this
  rw [← this, intervalIntegral.integral_of_le hσ]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
  rw [Real.toNNReal_add s.coe_nonneg hτ.1.le, Real.toNNReal_coe]
lemma super_gronwall (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (P : Measure Ω) [IsProbabilityMeasure P]
    {L : EuclideanSpace ℝ (Fin d) → ℝ} (hLm : Measurable L) {BL : ℝ} (hLb : ∀ x, |L x| ≤ BL)
    {C : ℝ} (hC0 : 0 ≤ C)
    {Hf : Ω → ℝ} (hHm : Measurable Hf) {BH : ℝ} (hHb : ∀ w, |Hf w| ≤ BH)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hstep : ∀ t' : ℝ≥0, s ≤ t' →
      ∫ w, L (X t' w) * Hf w ∂P - ∫ w, L (X s w) * Hf w ∂P ≤
        ∫ w, (∫ u in (s : ℝ)..(t' : ℝ), C * L (X u.toNNReal w)) * Hf w ∂P) :
    ∫ w, L (X t w) * Hf w ∂P ≤ (∫ w, L (X s w) * Hf w ∂P) * Real.exp (C * ((t : ℝ) - s)) := by
  let φ : ℝ → ℝ := fun σ => ∫ w, L (X (s + σ.toNNReal) w) * Hf w ∂P
  have hjoint : Measurable (fun p : ℝ × Ω => L (X (s + p.1.toNNReal) p.2) * Hf p.2) := by
    have : Measurable (fun p : ℝ × Ω => X (s + p.1.toNNReal) p.2) :=
      hXm.comp ((measurable_const.add (measurable_real_toNNReal.comp measurable_fst)).prodMk
        measurable_snd)
    exact (hLm.comp this).mul (hHm.comp measurable_snd)
  have hφm : Measurable φ := (hjoint.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hbd : ∀ (u : ℝ≥0) (w : Ω), |L (X u w) * Hf w| ≤ BL * BH := fun u w => by
    rw [abs_mul]; exact mul_le_mul (hLb _) (hHb w) (abs_nonneg _) ((abs_nonneg _).trans (hLb 0))
  have hφb : ∀ σ, |φ σ| ≤ BL * BH := fun σ => abs_integral_le_of_abs_le P fun w => hbd _ w
  have key : ∀ σ ∈ Set.Icc (0 : ℝ) ((t : ℝ) - s),
      φ σ ≤ φ 0 + C * ∫ τ in Set.Ioc (0 : ℝ) σ, φ τ := by
    intro σ hσ
    have h1 := hstep (s + σ.toNNReal) (le_add_of_nonneg_right zero_le)
    rw [super_A2 X hXm P hLm hLb C hHm hHb s hσ.1] at h1
    have hφ0 : φ 0 = ∫ w, L (X s w) * Hf w ∂P := by
      simp only [φ, Real.toNNReal_zero, add_zero]
    rw [hφ0]
    exact by linarith
  have hT : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hst)
  have hg := FunctionalInequalities.Analysis.le_mul_exp_of_le_add_integral_readable hC0 hφm
    ⟨BL * BH, fun σ _ => hφb σ⟩ key ((t : ℝ) - s) ⟨hT, le_rfl⟩
  have e3 : s + ((t : ℝ) - s).toNNReal = t := by
    rw [← NNReal.coe_sub (by exact_mod_cast hst), Real.toNNReal_coe, add_tsub_cancel_of_le hst]
  simp only [φ, e3, Real.toNNReal_zero, add_zero] at hg
  exact hg
end super
end EthierKurtz.C1
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.C1
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
lemma open_approx {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    ∃ g : ℕ → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ n x, 0 ≤ g n x ∧ g n x ≤ 1) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (U.indicator 1 x)) := by
  have hF : IsClosed Uᶜ := hU.isClosed_compl
  let g : ℕ → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) := fun n =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => 1 - (hF.apprSeq n x : ℝ), by fun_prop⟩ 1 (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have h1 := HasOuterApproxClosed.apprSeq_apply_le_one hF n x
        have h2 := HasOuterApproxClosed.apprSeq_apply_le_one hF n y
        have h1' : ((hF.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
        have h2' : ((hF.apprSeq n y : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h2
        have h3 := (hF.apprSeq n x).2
        have h4 := (hF.apprSeq n y).2
        rw [abs_le]; constructor <;> linarith)
  refine ⟨g, fun n x => ?_, fun x => ?_⟩
  · have h1 : ((hF.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x
    have h3 := (hF.apprSeq n x).2
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    constructor <;> linarith
  · have ht := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF)) x
    have ht' := (NNReal.continuous_coe.tendsto _).comp ht
    have := ht'.const_sub (1 : ℝ)
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    have heq : U.indicator 1 x = 1 - ((Uᶜ.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ) := by
      by_cases hx : x ∈ U <;> simp [hx, Set.indicator]
    rw [heq]
    exact this
noncomputable def OW (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ)
    {m : ℕ} (r : Fin m → ℝ≥0) (U : Fin m → Set (EuclideanSpace ℝ (Fin d))) (w : Ω) : ℝ :=
  h0 (X 0 w) * ∏ j, (U j).indicator 1 (X (r j) w)
lemma OW_nonneg (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ}
    (hh0 : ∀ x, 0 ≤ h0 x) {m : ℕ} (r : Fin m → ℝ≥0) (U : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (w : Ω) : 0 ≤ OW X h0 r U w :=
  mul_nonneg (hh0 _) (Finset.prod_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
lemma OW_le (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ}
    (hh0 : ∀ x, 0 ≤ h0 x) {m : ℕ} (r : Fin m → ℝ≥0) (U : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (w : Ω) : OW X h0 r U w ≤ ‖h0‖ := by
  unfold OW
  have h1 : ∏ j, (U j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (X (r j) w) ≤ 1 :=
    Finset.prod_le_one (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      fun j _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (by simp)
  have h2 : h0 (X 0 w) ≤ ‖h0‖ := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ h0.norm_coe_le_norm _)
  calc _ ≤ h0 (X 0 w) * 1 := mul_le_mul_of_nonneg_left h1 (hh0 _)
    _ ≤ ‖h0‖ := by rw [mul_one]; exact h2
lemma measurable_OW {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ)
    {m : ℕ} (r : Fin m → ℝ≥0) {U : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ j, IsOpen (U j)) : Measurable (OW X h0 r U) := by
  unfold OW
  exact (h0.continuous.measurable.comp (measurable_eval' hXm 0)).mul
    (Finset.measurable_prod _ fun j _ => (measurable_const.indicator (hU j).measurableSet).comp
      (measurable_eval' hXm (r j)))
noncomputable def Wt (C R : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(C * t)) * psiR R (Vf x)
lemma Wt_nonneg {C R : ℝ} (hR : 0 < R) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ Wt C R t x := mul_nonneg (Real.exp_pos _).le (psiV_bound hR x).1
lemma Wt_le {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Wt C R t x ≤ 2 * R := by
  unfold Wt
  have h1 : Real.exp (-(C * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ C * (t : ℝ) := mul_nonneg hC t.2; linarith)
  calc _ ≤ 1 * (2 * R) := mul_le_mul h1 (psiV_bound hR x).2 (psiV_bound hR x).1 zero_le_one
    _ = 2 * R := one_mul _
lemma Wt_continuous (C R : ℝ) (t : ℝ≥0) : Continuous (Wt (d := d) C R t) :=
  continuous_const.mul (psiR_contDiff.continuous.comp Vf_contDiff.continuous)
lemma intb (P : Measure Ω) [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ w, |g w| ≤ C) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun w => (Real.norm_eq_abs _).symm ▸ hC w)
lemma measurableSet_exists_le_of_fin {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) {C R lam : ℝ} {n : ℕ}
    (τ : Fin n → ℝ≥0) :
    MeasurableSet {w | ∃ k, lam ≤ Wt C R (τ k) (X (τ k) w)} := by
  have : {w | ∃ k, lam ≤ Wt C R (τ k) (X (τ k) w)} =
      ⋃ k, {w | lam ≤ Wt C R (τ k) (X (τ k) w)} := by ext w; simp
  rw [this]
  exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const
    ((Wt_continuous _ _ _).measurable.comp (measurable_eval' hXm _))
section maximal
variable
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X) {R : ℝ} (hR : 0 < R)
end maximal
end EthierKurtz.C1
open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.LOCF
variable {d : ℕ}
lemma shift_inner {Ω : Type*}
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (r s0 t0 : ℝ≥0) (hst : s0 ≤ t0) (w : Ω) :
    (∫ u in (s0 : ℝ)..(t0 : ℝ),
      diffusionOperator (fun x => (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => a (r + z.1, z.2))
          (u.toNNReal, x))
        (fun x => (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => b (r + z.1, z.2)) (u.toNNReal, x))
        f ((fun u w => X (r + u) w) u.toNNReal w)) =
    ∫ u in ((r + s0 : ℝ≥0) : ℝ)..((r + t0 : ℝ≥0) : ℝ),
      diffusionOperator (fun x => a (u.toNNReal, x)) (fun x => b (u.toNNReal, x)) f
        (X u.toNNReal w) := by
  rw [NNReal.coe_add, NNReal.coe_add, ← intervalIntegral.integral_comp_add_left]
  apply intervalIntegral.integral_congr
  intro u hu
  have hs0t0 : (s0 : ℝ) ≤ t0 := by exact_mod_cast hst
  rw [Set.uIcc_of_le hs0t0] at hu
  have hu0 : 0 ≤ u := le_trans s0.coe_nonneg hu.1
  have : ((r : ℝ) + u).toNNReal = r + u.toNNReal := by
    rw [Real.toNNReal_add r.coe_nonneg hu0, Real.toNNReal_coe]
  simp only [this]
end EthierKurtz.LOCF
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.LOC
open EthierKurtz.C1
instance instMeasurableSpaceNNRat : MeasurableSpace ℚ≥0 := ⊤
instance : DiscreteMeasurableSpace ℚ≥0 := ⟨fun _ => trivial⟩
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
def Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ r : ℝ≥0, ⨆ (_ : r ≤ s), MeasurableSpace.comap (X r) inferInstance
lemma Fil_mono (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {s t : ℝ≥0} (h : s ≤ t) :
    Fil X s ≤ Fil X t :=
  iSup_mono fun _ => iSup_mono' fun hr => ⟨hr.trans h, le_rfl⟩
lemma Fil_le {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : ℝ≥0) : Fil X s ≤ mΩ :=
  iSup_le fun r => iSup_le fun _ => (measurable_eval' hX r).comap_le
lemma comap_le_Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {r s : ℝ≥0} (h : r ≤ s) :
    MeasurableSpace.comap (X r) inferInstance ≤ Fil X s :=
  le_iSup₂ (f := fun r (_ : r ≤ s) => MeasurableSpace.comap (X r) inferInstance) r h
lemma measurableSet_Fil (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {r s : ℝ≥0} (h : r ≤ s)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    MeasurableSet[Fil X s] (X r ⁻¹' A) :=
  comap_le_Fil X h _ ⟨A, hA, rfl⟩
noncomputable def mpInc
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (s t : ℝ≥0) (w : Ω) : ℝ :=
  f (X t w) - f (X s w) - PI (Gf a b f) X s t w
def GB (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ T : ℝ≥0, ∃ M : ℝ, ∀ u : ℝ≥0, u ≤ T → ∀ x, |Gf a b f (u, x)| ≤ M
lemma GB_of_local
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) : GB a b := by
  intro f hf hfc T
  obtain ⟨M, -, hM⟩ := exists_gen_bound a b hlocal hf hfc T
  exact ⟨M, fun u hu x => (hM u hu x).1⟩
lemma exists_bound_smooth {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : ∃ B, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  exact ⟨max B 0, le_max_right _ _, fun x => ((Real.norm_eq_abs _) ▸ hB x).trans (le_max_left _ _)⟩
section mp
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
lemma mpInc_bound (hgb : GB a b) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (T : ℝ≥0) :
    ∃ C, 0 ≤ C ∧ ∀ (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0), s ≤ t → t ≤ T →
      ∀ w, |mpInc a b f X s t w| ≤ C := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_smooth hf hfc
  obtain ⟨M, hM⟩ := hgb f hf hfc T
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by simp) 0)
  refine ⟨B + B + M * T, by positivity, fun X s t hst htT w => ?_⟩
  have h1 := abs_PI_le (Gf a b f) X (T := T) (M := M) (fun u hu x => hM u hu x) hst htT w
  have h2 : M * ((t : ℝ) - s) ≤ M * T := by
    apply mul_le_mul_of_nonneg_left _ hM0
    have : (0 : ℝ) ≤ s := s.2
    have : (t : ℝ) ≤ T := by exact_mod_cast htT
    linarith
  unfold mpInc
  calc |f (X t w) - f (X s w) - PI (Gf a b f) X s t w|
      ≤ |f (X t w)| + |f (X s w)| + |PI (Gf a b f) X s t w| := by
        have := abs_sub (f (X t w) - f (X s w)) (PI (Gf a b f) X s t w)
        have := abs_sub (f (X t w)) (f (X s w))
        linarith
    _ ≤ B + B + M * T := by linarith [hB (X t w), hB (X s w)]
lemma measurable_mpInc (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ≥0) :
    Measurable (mpInc a b f X s t) := by
  unfold mpInc
  exact ((hf.continuous.measurable.comp (measurable_eval' hX t)).sub
    (hf.continuous.measurable.comp (measurable_eval' hX s))).sub
    (measurable_PI hX (measurable_gen a b ha hb hf).1 s t)
lemma integrable_of_bound {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g P) {C : ℝ} (hC : ∀ w, |g w| ≤ C) : Integrable g P :=
  Integrable.of_bound hg C (ae_of_all _ fun w => (Real.norm_eq_abs _).symm ▸ hC w)
lemma hist_cyl (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (r : Fin n → ℝ≥0) (hr : ∀ i, r i ≤ s)
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (hU : ∀ i, IsOpen (U i)) :
    ∫ w, mpInc a b f X s t w * ∏ i, (U i).indicator 1 (X (r i) w) ∂P = 0 := by
  choose g hg01 hgt using fun i => open_approx (hU i)
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω) hgb hf hfc t
  have hmp := measurable_mpInc ha hb hX.1 hf s t
  have hk : ∀ k : ℕ, ∫ w, mpInc a b f X s t w * ∏ i, g i k (X (r i) w) ∂P = 0 := by
    intro k
    have := hX.2.2 f hf hfc s t hst n r hr (fun i => g i k)
    simpa [mpInc, PI_Gf_eq] using this
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k w => mpInc a b f X s t w * ∏ i, g i k (X (r i) w))
    (f := fun w => mpInc a b f X s t w * ∏ i, (U i).indicator 1 (X (r i) w))
    (fun _ => C) (fun k => ?_) (integrable_const C) (fun k => ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => ?_)
  · simp only [hk] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds)
  · exact (hmp.mul (Finset.measurable_prod _ fun i _ =>
      (g i k).continuous.measurable.comp (measurable_eval' hX.1 (r i)))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs]
    have : ‖∏ i, g i k (X (r i) w)‖ ≤ 1 := by
      rw [norm_prod]
      apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
      intro i _
      rw [Real.norm_eq_abs, abs_of_nonneg (hg01 i k _).1]; exact (hg01 i k _).2
    calc |mpInc a b f X s t w| * ‖∏ i, g i k (X (r i) w)‖ ≤ C * 1 :=
          mul_le_mul (hC X s t hst le_rfl w) this (norm_nonneg _) hC0
      _ = C := mul_one C
  · exact (tendsto_finsetProd _ fun i _ => hgt i (X (r i) w)).const_mul _
def cyl (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) : Set (Set Ω) :=
  {A | ∃ (n : ℕ) (r : Fin n → ℝ≥0) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, r i ≤ s) ∧ (∀ i, IsOpen (U i)) ∧ A = {w | ∀ i, X (r i) w ∈ U i}}
lemma isPiSystem_cyl (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) :
    IsPiSystem (cyl X s) := by
  rintro A ⟨n, r, U, hr, hU, rfl⟩ B ⟨m, r', U', hr', hU', rfl⟩ -
  refine ⟨n + m, Fin.append r r', Fin.append U U', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hr, hr']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hU, hU']
  · ext w
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [h1, h2]
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd m i),
        fun i => by simpa using h (Fin.natAdd n i)⟩
lemma Fil_eq_generateFrom (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) :
    Fil X s = MeasurableSpace.generateFrom (cyl X s) := by
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    rw [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin d)), borel,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨1, fun _ => r, fun _ => U, fun _ => hr, fun _ => hU, ?_⟩
    ext w; simp
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, r, U, hr, hU, rfl⟩
    have : {w | ∀ i, X (r i) w ∈ U i} = ⋂ i, X (r i) ⁻¹' U i := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Fil X (hr i) (hU i).measurableSet
lemma setIntegral_mpInc (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ A, MeasurableSet[Fil X s] A → ∫ w in A, mpInc a b f X s t w ∂P = 0 := by
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω) hgb hf hfc t
  have hmp := measurable_mpInc ha hb hX.1 hf s t
  have hint : Integrable (mpInc a b f X s t) P :=
    integrable_of_bound hmp.aestronglyMeasurable (fun w => hC X s t hst le_rfl w)
  have hle := Fil_le hX.1 s
  have htot : ∫ w, mpInc a b f X s t w ∂P = 0 := by
    have := hist_cyl ha hb hgb hX hf hfc hst (n := 0) Fin.elim0 (fun i => i.elim0)
      Fin.elim0 (fun i => i.elim0)
    simpa using this
  intro A hA
  refine MeasurableSpace.induction_on_inter (C := fun A _ => ∫ w in A, mpInc a b f X s t w ∂P = 0)
    (Fil_eq_generateFrom X s) (isPiSystem_cyl X s) (by simp) ?_ ?_ ?_ A hA
  · rintro _ ⟨n, r, U, hr, hU, rfl⟩
    rw [← integral_indicator (hle _ ((Fil_eq_generateFrom X s) ▸
      MeasurableSpace.measurableSet_generateFrom ⟨n, r, U, hr, hU, rfl⟩))]
    rw [← hist_cyl ha hb hgb hX hf hfc hst r hr U hU]
    congr 1; funext w
    by_cases hw : ∀ i, X (r i) w ∈ U i
    · rw [Set.indicator_of_mem (by exact hw), Finset.prod_eq_one (fun i _ => by
        simp [Set.indicator_of_mem (hw i)]), mul_one]
    · rw [Set.indicator_of_notMem (by exact hw)]
      push_neg at hw
      obtain ⟨i, hi⟩ := hw
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi]),
        mul_zero]
  · intro B hB hB0
    rw [setIntegral_compl (hle _ hB) hint, htot, hB0, sub_zero]
  · intro F hdisj hFm hF0
    rw [integral_iUnion (fun i => hle _ (hFm i)) hdisj hint.integrableOn]
    simp [hF0]
lemma hist_general (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) {G : Ω → ℝ} (hG : StronglyMeasurable[Fil X s] G)
    {K : ℝ} (hK : ∀ w, |G w| ≤ K) :
    ∫ w, G w * mpInc a b f X s t w ∂P = 0 := by
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω) hgb hf hfc t
  have hmp := measurable_mpInc ha hb hX.1 hf s t
  have hint : Integrable (mpInc a b f X s t) P :=
    integrable_of_bound hmp.aestronglyMeasurable (fun w => hC X s t hst le_rfl w)
  have hle := Fil_le hX.1 s
  have : SigmaFinite (P.trim hle) := inferInstance
  have h0 : (0 : Ω → ℝ) =ᵐ[P] P[mpInc a b f X s t | Fil X s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hint (fun _ _ _ => integrableOn_zero)
      (fun A hA _ => ?_) aestronglyMeasurable_zero
    rw [setIntegral_mpInc ha hb hgb hX hf hfc hst A hA]; simp
  have hGm : Measurable G := (hG.mono hle).measurable
  have hGi : Integrable (G * mpInc a b f X s t) P := by
    refine integrable_of_bound (C := K * C) (hGm.mul hmp).aestronglyMeasurable fun w => ?_
    simp only [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hK w) (hC X s t hst le_rfl w) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hK w))
  have h1 := condExp_mul_of_stronglyMeasurable_left hG hGi hint
  calc ∫ w, G w * mpInc a b f X s t w ∂P
      = ∫ w, (P[G * mpInc a b f X s t | Fil X s]) w ∂P := (integral_condExp hle).symm
    _ = ∫ w, (G * P[mpInc a b f X s t | Fil X s]) w ∂P := integral_congr_ae h1
    _ = 0 := by
        rw [integral_eq_zero_of_ae]
        filter_upwards [h0] with w hw
        simp [← hw]
lemma ii_path (hgb : GB a b) (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (w : Ω) (s t : ℝ) :
    IntervalIntegrable (fun u : ℝ => Gf a b f (u.toNNReal, X u.toNNReal w)) volume s t := by
  obtain ⟨M, hM⟩ := hgb f hf hfc (max s t).toNNReal
  have hG : Measurable (Gf a b f) := (measurable_gen a b ha hb hf).1
  have h1 := measurable_path hX hG
  have h2 : Measurable (fun u : ℝ => (u, w)) := measurable_id.prodMk measurable_const
  have hm : Measurable (fun u : ℝ => Gf a b f (u.toNNReal, X u.toNNReal w)) := by
    have := h1.comp h2
    simpa only [Function.comp_def] using this
  rw [intervalIntegrable_iff]
  have hvol : volume (Set.uIoc s t) ≠ ⊤ := by
    rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  refine Measure.integrableOn_of_bounded (M := M) hvol hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun u hu => ?_)
  rw [Real.norm_eq_abs]
  refine hM _ ?_ _
  exact Real.toNNReal_le_toNNReal hu.2
lemma PI_add (hgb : GB a b) (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (s t u : ℝ≥0) (w : Ω) :
    PI (Gf a b f) X s t w + PI (Gf a b f) X t u w = PI (Gf a b f) X s u w := by
  unfold PI
  exact intervalIntegral.integral_add_adjacent_intervals
    (ii_path hgb ha hb hX hf hfc w _ _) (ii_path hgb ha hb hX hf hfc w _ _)
lemma mpInc_add (hgb : GB a b) (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (s t u : ℝ≥0) (w : Ω) :
    mpInc a b f X s t w + mpInc a b f X t u w = mpInc a b f X s u w := by
  unfold mpInc
  rw [← PI_add hgb ha hb hX hf hfc s t u w]; ring
lemma mpInc_self (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ≥0) (w : Ω) : mpInc a b f X s s w = 0 := by
  simp [mpInc, PI]
lemma measurable_mpInc_var (hgb : GB a b) (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {α β : Ω → ℝ≥0} (hα : Measurable α) (hβ : Measurable β) :
    Measurable (fun w => mpInc a b f X (α w) (β w) w) := by
  have hF : Measurable (Function.uncurry fun (t : ℝ≥0) (w : Ω) => PI (Gf a b f) X 0 t w) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun w => ?_)
      (fun t => measurable_PI hX (measurable_gen a b ha hb hf).1 0 t)
    unfold PI
    exact (intervalIntegral.continuous_primitive (ii_path hgb ha hb hX hf hfc w) _).comp
      NNReal.continuous_coe
  have e : (fun w => mpInc a b f X (α w) (β w) w) = fun w =>
      f (X (β w) w) - f (X (α w) w) -
        (PI (Gf a b f) X 0 (β w) w - PI (Gf a b f) X 0 (α w) w) := by
    funext w
    unfold mpInc
    rw [← PI_add hgb ha hb hX hf hfc 0 (α w) (β w) w]; ring
  rw [e]
  have hXβ : Measurable (fun w => X (β w) w) := hX.comp (hβ.prodMk measurable_id)
  have hXα : Measurable (fun w => X (α w) w) := hX.comp (hα.prodMk measurable_id)
  exact ((hf.continuous.measurable.comp hXβ).sub (hf.continuous.measurable.comp hXα)).sub
    ((hF.comp (hβ.prodMk measurable_id)).sub (hF.comp (hα.prodMk measurable_id)))
lemma os_fin (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) {G : Ω → ℝ} (hG : StronglyMeasurable[Fil X s] G)
    {K : ℝ} (hK : ∀ w, |G w| ≤ K) (V : Finset ℝ≥0) :
    ∀ τ : Ω → ℝ≥0, Measurable τ → (∀ w, τ w ∈ V ∨ t ≤ τ w) →
      (∀ v ∈ V, v < t → MeasurableSet[Fil X v] {w | τ w = v}) →
      ∫ w, G w * mpInc a b f X (min s (τ w)) (min t (τ w)) w ∂P = 0 := by
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω) hgb hf hfc t
  have hle := Fil_le hX.1
  have hGm : Measurable G := (hG.mono (hle s)).measurable
  have hK0 : ∀ w, 0 ≤ K := fun w => le_trans (abs_nonneg _) (hK w)
  induction V using Finset.induction_on_max with
  | empty =>
    intro τ _ hτ _
    have : ∀ w, τ w ≥ t := fun w => by simpa using hτ w
    have e : ∀ w, mpInc a b f X (min s (τ w)) (min t (τ w)) w = mpInc a b f X s t w := by
      intro w; rw [min_eq_left (hst.trans (this w)), min_eq_left (this w)]
    simp_rw [e]
    exact hist_general ha hb hgb hX hf hfc hst hG hK
  | insert v V hlt ih =>
    intro τ hτm hτ hmeas
    by_cases hvt : t ≤ v
    · refine ih τ hτm (fun w => ?_) (fun u hu hut => hmeas u (Finset.mem_insert_of_mem hu) hut)
      rcases hτ w with h | h
      · rcases Finset.mem_insert.1 h with h | h
        · exact Or.inr (h ▸ hvt)
        · exact Or.inl h
      · exact Or.inr h
    push_neg at hvt
    set τ' : Ω → ℝ≥0 := fun w => if τ w = v then t else τ w with hτ'
    have hv_meas : MeasurableSet[Fil X v] {w | τ w = v} := hmeas v (Finset.mem_insert_self _ _) hvt
    have hτ'm : Measurable τ' := by
      refine Measurable.ite ?_ measurable_const hτm
      exact hle v _ hv_meas
    have h1 := ih τ' hτ'm (fun w => by
      simp only [τ']
      split_ifs with h
      · exact Or.inr le_rfl
      · rcases hτ w with h' | h'
        · rcases Finset.mem_insert.1 h' with h' | h'
          · exact absurd h' h
          · exact Or.inl h'
        · exact Or.inr h') (fun u hu hut => by
      have hne : u ≠ v := fun h => lt_irrefl _ (h ▸ hlt u hu)
      have : {w | τ' w = u} = {w | τ w = u} := by
        ext w; simp only [τ', Set.mem_setOf_eq]
        split_ifs with h
        · constructor
          · intro h'; exact absurd h' (ne_of_gt hut)
          · intro h'; exact absurd (h'.symm.trans h) hne
        · rfl
      rw [this]; exact hmeas u (Finset.mem_insert_of_mem hu) hut)
    have hid : ∀ w, mpInc a b f X (min s (τ w)) (min t (τ w)) w =
        mpInc a b f X (min s (τ' w)) (min t (τ' w)) w -
          ({w | τ w = v}.indicator 1 w) * mpInc a b f X (max s v) t w := by
      intro w
      simp only [τ']
      by_cases h : τ w = v
      · simp only [h, if_true, Set.indicator_of_mem (show w ∈ {w | τ w = v} from h),
          Pi.one_apply, one_mul, min_self, min_eq_left hst, min_eq_right hvt.le]
        rcases le_total v s with hvs | hvs
        · rw [min_eq_right hvs, max_eq_left hvs, mpInc_self]; ring
        · rw [min_eq_left hvs, max_eq_right hvs,
            ← mpInc_add hgb ha hb hX.1 hf hfc s v t w]; ring
      · simp only [h, if_false, Set.indicator_of_notMem (show w ∉ {w | τ w = v} from h),
          zero_mul, sub_zero]
    simp_rw [hid, mul_sub]
    have hbd : ∀ (α β : Ω → ℝ≥0), Measurable α → Measurable β → (∀ w, α w ≤ β w) →
        (∀ w, β w ≤ t) → Integrable (fun w => G w * mpInc a b f X (α w) (β w) w) P := by
      intro α β hα hβ hαβ hβt
      refine integrable_of_bound (C := K * C)
        (hGm.mul (measurable_mpInc_var hgb ha hb hX.1 hf hfc hα hβ)).aestronglyMeasurable
        fun w => ?_
      rw [abs_mul]
      exact mul_le_mul (hK w) (hC X _ _ (hαβ w) (hβt w) w) (abs_nonneg _) (hK0 w)
    rw [integral_sub]
    · rw [h1, zero_sub, neg_eq_zero]
      have hGv : StronglyMeasurable[Fil X (max s v)]
          (fun w => G w * {w | τ w = v}.indicator 1 w) := by
        refine (hG.mono (Fil_mono X (le_max_left _ _))).mul ?_
        refine (Measurable.indicator measurable_const ?_).stronglyMeasurable
        exact (Fil_mono X (le_max_right s v)) _ hv_meas
      have := hist_general ha hb hgb hX hf hfc (max_le hst hvt.le) hGv (K := K) (fun w => by
        rw [abs_mul]
        by_cases h : τ w = v
        · simp [Set.indicator_of_mem (show w ∈ {w | τ w = v} from h), hK w]
        · simp [Set.indicator_of_notMem (show w ∉ {w | τ w = v} from h), hK0 w])
      rw [← this]; congr 1; funext w; ring
    · exact hbd _ _ (measurable_const.min hτ'm) (measurable_const.min hτ'm)
        (fun w => min_le_min_right _ hst) (fun w => min_le_left _ _)
    · refine integrable_of_bound (C := K * (1 * C)) ?_ fun w => ?_
      · exact (hGm.mul ((Measurable.indicator measurable_const (hle v _ hv_meas)).mul
          (measurable_mpInc ha hb hX.1 hf _ _))).aestronglyMeasurable
      · rw [abs_mul, abs_mul]
        refine mul_le_mul (hK w) (mul_le_mul ?_ (hC X _ _ (max_le hst hvt.le) le_rfl w)
          (abs_nonneg _) zero_le_one) (by positivity) (hK0 w)
        by_cases h : τ w = v
        · simp [Set.indicator_of_mem (show w ∈ {w | τ w = v} from h)]
        · simp [Set.indicator_of_notMem (show w ∉ {w | τ w = v} from h)]
lemma optional_stopping (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) {G : Ω → ℝ} (hG : StronglyMeasurable[Fil X s] G)
    {K : ℝ} (hK : ∀ w, |G w| ≤ K) (τ : Ω → ℚ≥0)
    (hτ : ∀ v : ℚ≥0, MeasurableSet[Fil X v] {w | τ w = v}) :
    ∫ w, G w * mpInc a b f X (min s (τ w)) (min t (τ w)) w ∂P = 0 := by
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω) hgb hf hfc t
  have hle := Fil_le hX.1
  have hGm : Measurable G := (hG.mono (hle s)).measurable
  have hK0 : ∀ w, 0 ≤ K := fun w => le_trans (abs_nonneg _) (hK w)
  have hτm : Measurable τ := measurable_to_countable' fun v => hle (v : ℝ≥0) _ (hτ v)
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ≥0
  set F : ℕ → Finset ℚ≥0 := fun n => (Finset.range n).image e
  set τn : ℕ → Ω → ℝ≥0 := fun n w => if τ w ∈ F n then (τ w : ℝ≥0) else t
  have hτnm : ∀ n, Measurable (τn n) := by
    intro n
    refine Measurable.ite ?_ ((measurable_of_countable (fun q : ℚ≥0 => (q : ℝ≥0))).comp hτm) measurable_const
    exact hτm (Set.toFinite _).measurableSet
  have h0 : ∀ n, ∫ w, G w * mpInc a b f X (min s (τn n w)) (min t (τn n w)) w ∂P = 0 := by
    intro n
    refine os_fin ha hb hgb hX hf hfc hst hG hK ((F n).image (fun q : ℚ≥0 => (q : ℝ≥0)))
      (τn n) (hτnm n) (fun w => ?_) (fun v hv hvt => ?_)
    · simp only [τn]
      split_ifs with h
      · exact Or.inl (Finset.mem_image_of_mem _ h)
      · exact Or.inr le_rfl
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
      have : {w | τn n w = (q : ℝ≥0)} = {w | τ w = q} := by
        ext w; simp only [τn, Set.mem_setOf_eq]
        split_ifs with h
        · exact ⟨fun h' => by exact_mod_cast h', fun h' => by rw [h']⟩
        · constructor
          · intro h'; exact absurd h' (ne_of_gt hvt)
          · intro h'; exact absurd (h' ▸ hq) h
      rw [this]
      exact hτ q
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n w => G w * mpInc a b f X (min s (τn n w)) (min t (τn n w)) w)
    (f := fun w => G w * mpInc a b f X (min s (τ w)) (min t (τ w)) w)
    (fun _ => K * C)
    (fun n => (hGm.mul (measurable_mpInc_var hgb ha hb hX.1 hf hfc
      (measurable_const.min (hτnm n)) (measurable_const.min (hτnm n)))).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK w) (hC X _ _ (min_le_min_right _ hst) (min_le_left _ _) w)
        (abs_nonneg _) (hK0 w))
    (ae_of_all _ fun w => by
      obtain ⟨k, hk⟩ := he (τ w)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      have : τ w ∈ F n := Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩
      simp only [τn, if_pos this])
  simp only [h0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds
end mp
end EthierKurtz.LOC
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
attribute [local instance] Classical.propDecidable
noncomputable def qs (t : ℝ≥0) (n : ℕ) : ℚ≥0 := (⌊(t : ℝ) * (n + 1)⌋₊ : ℚ≥0) / (n + 1)
lemma qs_coe (t : ℝ≥0) (n : ℕ) :
    (((qs t n : ℚ≥0) : ℝ≥0) : ℝ) = (⌊(t : ℝ) * (n + 1)⌋₊ : ℝ) / (n + 1) := by
  simp [qs]
lemma qs_le (t : ℝ≥0) (n : ℕ) : ((qs t n : ℚ≥0) : ℝ≥0) ≤ t := by
  rw [← NNReal.coe_le_coe, qs_coe, div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)
lemma qs_ge (t : ℝ≥0) (n : ℕ) :
    (t : ℝ) - 1 / ((n : ℝ) + 1) ≤ (((qs t n : ℚ≥0) : ℝ≥0) : ℝ) := by
  rw [qs_coe, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  have := Nat.lt_floor_add_one ((t : ℝ) * (n + 1))
  linarith
lemma dist_qs (t : ℝ≥0) (n : ℕ) :
    dist ((qs t n : ℚ≥0) : ℝ≥0) t ≤ 1 / ((n : ℝ) + 1) := by
  rw [NNReal.dist_eq, abs_le]
  have h1 := qs_ge t n
  have h2 : (((qs t n : ℚ≥0) : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast qs_le t n
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  constructor <;> linarith
lemma qs_tendsto (t : ℝ≥0) :
    Tendsto (fun n => ((qs t n : ℚ≥0) : ℝ≥0)) atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => dist_qs t n) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat
def UCset : Set (ℚ≥0 → E d) :=
  {ζ | ∀ N k : ℕ, ∃ m : ℕ, ∀ q q' : ℚ≥0, (q : ℝ≥0) ≤ N → (q' : ℝ≥0) ≤ N →
    dist (q : ℝ≥0) (q' : ℝ≥0) < 1 / ((m : ℝ) + 1) → dist (ζ q) (ζ q') ≤ 1 / ((k : ℝ) + 1)}
lemma measurableSet_UCset : MeasurableSet (UCset (d := d)) := by
  have : (UCset (d := d)) = ⋂ N : ℕ, ⋂ k : ℕ, ⋃ m : ℕ, ⋂ q : ℚ≥0, ⋂ q' : ℚ≥0,
      ⋂ (_ : (q : ℝ≥0) ≤ N ∧ (q' : ℝ≥0) ≤ N ∧
        dist (q : ℝ≥0) (q' : ℝ≥0) < 1 / ((m : ℝ) + 1)),
      {ζ : ℚ≥0 → E d | dist (ζ q) (ζ q') ≤ 1 / ((k : ℝ) + 1)} := by
    ext ζ
    simp only [UCset, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h N k
      obtain ⟨m, hm⟩ := h N k
      exact ⟨m, fun q q' hq => hm q q' hq.1 hq.2.1 hq.2.2⟩
    · intro h N k
      obtain ⟨m, hm⟩ := h N k
      exact ⟨m, fun q q' h1 h2 h3 => hm q q' ⟨h1, h2, h3⟩⟩
  rw [this]
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le ((measurable_pi_apply q).dist (measurable_pi_apply q'))
    measurable_const
lemma exists_k (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, 1 / ((k : ℝ) + 1) < ε :=
  exists_nat_one_div_lt hε
noncomputable def Lext (ζ : ℚ≥0 → E d) (u : ℝ≥0) : E d :=
  limUnder atTop (fun n => ζ (qs u n))
lemma tendsto_Lext {ζ : ℚ≥0 → E d} (hζ : ζ ∈ UCset) (u : ℝ≥0) :
    Tendsto (fun n => ζ (qs u n)) atTop (𝓝 (Lext ζ u)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_k ε hε
  obtain ⟨m, hm⟩ := hζ (⌈(u : ℝ)⌉₊) k
  refine ⟨2 * (m + 1), fun n hn => ?_⟩
  have hu : (u : ℝ≥0) ≤ (⌈(u : ℝ)⌉₊ : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]; push_cast; exact Nat.le_ceil _
  refine lt_of_le_of_lt (hm _ _ ((qs_le u n).trans hu) ((qs_le u _).trans hu) ?_) hk
  have h1 := dist_qs u n
  have h2 := dist_qs u (2 * (m + 1))
  have hn' : ((2 * (m + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : 1 / ((n : ℝ) + 1) ≤ 1 / (2 * ((m : ℝ) + 1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast at hn'; linarith
  have e2 : 1 / (((2 * (m + 1) : ℕ) : ℝ) + 1) ≤ 1 / (2 * ((m : ℝ) + 1)) := by
    apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
  have e3 : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
    field_simp; ring
  calc dist ((qs u n : ℚ≥0) : ℝ≥0) ((qs u (2 * (m + 1)) : ℚ≥0) : ℝ≥0)
      ≤ dist ((qs u n : ℚ≥0) : ℝ≥0) u + dist u ((qs u (2 * (m + 1)) : ℚ≥0) : ℝ≥0) :=
        dist_triangle _ _ _
    _ < 1 / ((m : ℝ) + 1) := by
        rw [dist_comm u]
        have : 1 / ((n : ℝ) + 1) + 1 / (((2 * (m + 1) : ℕ) : ℝ) + 1) < 1 / ((m : ℝ) + 1) := by
          have : 1 / ((n : ℝ) + 1) < 1 / (2 * ((m : ℝ) + 1)) := by
            apply one_div_lt_one_div_of_lt (by positivity)
            push_cast at hn'; linarith
          linarith
        linarith
lemma Lext_continuous {ζ : ℚ≥0 → E d} (hζ : ζ ∈ UCset) : Continuous (Lext ζ) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨k, hk⟩ := exists_k ε hε
  obtain ⟨m, hm⟩ := hζ (⌈(u : ℝ)⌉₊ + 1) k
  refine ⟨min 1 (1 / (2 * ((m : ℝ) + 1))), by positivity, fun u' hu' => ?_⟩
  have hu'1 : dist u' u < 1 := lt_of_lt_of_le hu' (min_le_left _ _)
  have hu'2 : dist u' u < 1 / (2 * ((m : ℝ) + 1)) := lt_of_lt_of_le hu' (min_le_right _ _)
  have hN : ∀ v : ℝ≥0, dist v u < 1 ∨ v = u → (v : ℝ≥0) ≤ ((⌈(u : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0) := by
    intro v hv
    rw [← NNReal.coe_le_coe]; push_cast
    have := Nat.le_ceil (u : ℝ)
    rcases hv with hv | rfl
    · rw [NNReal.dist_eq, abs_lt] at hv; linarith
    · linarith
  have hlim := (tendsto_Lext hζ u').dist (tendsto_Lext hζ u)
  have hev : ∀ᶠ n in atTop, dist (ζ (qs u' n)) (ζ (qs u n)) ≤ 1 / ((k : ℝ) + 1) := by
    have hδ : 0 < 1 / (2 * ((m : ℝ) + 1)) - dist u' u := by linarith
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt (half_pos hδ)
    filter_upwards [eventually_ge_atTop n0] with n hn
    refine hm _ _ ((qs_le u' n).trans (hN u' (Or.inl hu'1)))
      ((qs_le u n).trans (hN u (Or.inr rfl))) ?_
    have h1 := dist_qs u' n
    have h2 := dist_qs u n
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((n0 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by linarith : n0 + 1 ≤ n + 1))
    have e3 : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
      field_simp; ring
    calc dist ((qs u' n : ℚ≥0) : ℝ≥0) ((qs u n : ℚ≥0) : ℝ≥0)
        ≤ dist ((qs u' n : ℚ≥0) : ℝ≥0) u' + dist u' u + dist u ((qs u n : ℚ≥0) : ℝ≥0) :=
          dist_triangle4 _ _ _ _
      _ < 1 / ((m : ℝ) + 1) := by
          have : 0 < 1 / (2 * ((m : ℝ) + 1)) := by positivity
          rw [dist_comm u]; linarith
  have := le_of_tendsto hlim hev
  exact lt_of_le_of_lt this hk
noncomputable def ext (ζ : ℚ≥0 → E d) : ℝ≥0 → E d :=
  if ζ ∈ UCset then Lext ζ else fun _ => ζ 0
lemma ext_continuous (ζ : ℚ≥0 → E d) : Continuous (ext ζ) := by
  unfold ext; split_ifs with h
  · exact Lext_continuous h
  · exact continuous_const
lemma UCset_of_continuous {Y : ℝ≥0 → E d} (hY : Continuous Y) :
    (fun q : ℚ≥0 => Y q) ∈ UCset := by
  intro N k
  have hc : IsCompact (Set.Icc (0 : ℝ≥0) N) := isCompact_Icc
  have huc := hc.uniformContinuousOn_of_continuous hY.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨m, fun q q' hq hq' hqq => (hδ' _ ⟨bot_le, hq⟩ _ ⟨bot_le, hq'⟩
    (lt_trans hqq hm)).le⟩
lemma ext_of_continuous {Y : ℝ≥0 → E d} (hY : Continuous Y) :
    ext (fun q : ℚ≥0 => Y q) = Y := by
  funext u
  unfold ext; rw [if_pos (UCset_of_continuous hY)]
  exact tendsto_nhds_unique (tendsto_Lext (UCset_of_continuous hY) u)
    ((hY.tendsto u).comp (qs_tendsto u))
lemma measurable_ext_apply (u : ℝ≥0) : Measurable (fun ζ : ℚ≥0 → E d => ext ζ u) := by
  have h1 : Measurable (fun ζ : ℚ≥0 → E d => Lext ζ u) := by
    have := StronglyMeasurable.limUnder (l := atTop)
      (f := fun (n : ℕ) (ζ : ℚ≥0 → E d) => ζ (qs u n))
      (fun n => (measurable_pi_apply _).stronglyMeasurable)
    exact this.measurable
  have : (fun ζ : ℚ≥0 → E d => ext ζ u) =
      (UCset (d := d)).piecewise (fun ζ => Lext ζ u) (fun ζ => ζ 0) := by
    funext ζ; unfold ext; by_cases h : ζ ∈ UCset
    · rw [if_pos h, Set.piecewise_eq_of_mem _ _ _ h]
    · rw [if_neg h, Set.piecewise_eq_of_notMem _ _ _ h]
  rw [this]
  exact Measurable.piecewise measurableSet_UCset h1 (measurable_pi_apply _)
lemma measurable_ext :
    Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => ext p.2 p.1) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun u ζ => ext ζ u)
    (fun ζ => ext_continuous ζ) (fun u => measurable_ext_apply u)
end EthierKurtz.LOC
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
open EthierKurtz.C1
variable {d : ℕ}
def RP {Ω : Type*} (X : ℝ≥0 → Ω → E d) (w : Ω) : ℚ≥0 → E d := fun q => X q w
lemma measurable_RP {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → E d}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) : Measurable (RP X) :=
  measurable_pi_lambda _ fun q => measurable_eval' hX q
def AgreeOn (q : ℚ≥0) (π π' : ℚ≥0 → E d) : Prop := ∀ q' ≤ q, π q' = π' q'
lemma AgreeOn.symm {q : ℚ≥0} {π π' : ℚ≥0 → E d} (h : AgreeOn q π π') : AgreeOn q π' π :=
  fun q' hq' => (h q' hq').symm
lemma AgreeOn.mono {q q₁ : ℚ≥0} {π π' : ℚ≥0 → E d} (h : AgreeOn q π π') (hq : q₁ ≤ q) :
    AgreeOn q₁ π π' := fun q' hq' => h q' (hq'.trans hq)
def IsRule (σ : (ℚ≥0 → E d) → ℚ≥0) : Prop :=
  ∀ q π π', AgreeOn q π π' → (σ π ≤ q ↔ σ π' ≤ q)
lemma IsRule.eq_of_agree_le {σ : (ℚ≥0 → E d) → ℚ≥0} (hσ : IsRule σ) {q : ℚ≥0}
    {π π' : ℚ≥0 → E d} (h : AgreeOn q π π') (hq : σ π ≤ q) : σ π' = σ π := by
  have h1 : σ π' ≤ σ π := (hσ (σ π) π π' (h.mono hq)).1 le_rfl
  have h2 : σ π ≤ σ π' := (hσ (σ π') π π' (h.mono (h1.trans hq))).2 le_rfl
  exact le_antisymm h1 h2
lemma IsRule.eq_of_agree {σ : (ℚ≥0 → E d) → ℚ≥0} (hσ : IsRule σ)
    {π π' : ℚ≥0 → E d} (h : AgreeOn (σ π) π π') : σ π' = σ π :=
  hσ.eq_of_agree_le h le_rfl
def Stop (σ : (ℚ≥0 → E d) → ℚ≥0) (π : ℚ≥0 → E d) : ℚ≥0 → E d := fun q => π (min q (σ π))
def StopAt (v : ℚ≥0) (π : ℚ≥0 → E d) : ℚ≥0 → E d := fun q => π (min q v)
lemma agree_StopAt (v : ℚ≥0) (π : ℚ≥0 → E d) : AgreeOn v π (StopAt v π) :=
  fun q' hq' => by simp [StopAt, min_eq_left hq']
lemma measurable_of_le_sets {α : Type*} [MeasurableSpace α] {τ : α → ℚ≥0}
    (h : ∀ q, MeasurableSet {x | τ x ≤ q}) : Measurable τ := by
  refine measurable_to_countable' fun v => ?_
  have : τ ⁻¹' {v} = {x | τ x ≤ v} \ ⋃ q ∈ {q : ℚ≥0 | q < v}, {x | τ x ≤ q} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_diff, Set.mem_setOf_eq,
      Set.mem_iUnion, exists_prop, not_exists, not_and, not_le]
    constructor
    · rintro rfl; exact ⟨le_rfl, fun q hq => hq⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm h1 (by
        by_contra hc; push_neg at hc
        exact lt_irrefl _ (h2 _ hc))
  rw [this]
  exact (h v).diff (MeasurableSet.biUnion (Set.to_countable _) fun q _ => h q)
lemma measurable_Stop {σ : (ℚ≥0 → E d) → ℚ≥0} (hσ : Measurable σ) :
    Measurable (Stop σ) := by
  refine measurable_pi_lambda _ fun q => ?_
  have : (fun π : ℚ≥0 → E d => Stop σ π q) =
      (fun p : (ℚ≥0 → E d) × ℚ≥0 => p.1 (min q p.2)) ∘ (fun π => (π, σ π)) := rfl
  rw [this]
  exact (measurable_from_prod_countable_left fun v => measurable_pi_apply (min q v)).comp
    (measurable_id.prodMk hσ)
lemma IsRule.measurableSet_Fil {σ : (ℚ≥0 → E d) → ℚ≥0} (hσ : IsRule σ) (hσm : Measurable σ)
    {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → E d) (v : ℚ≥0) :
    MeasurableSet[Fil X v] {w | σ (RP X w) = v} := by
  have e : {w | σ (RP X w) = v} = (fun w => StopAt v (RP X w)) ⁻¹' {π | σ π = v} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · intro h
      have := hσ.eq_of_agree_le (agree_StopAt v (RP X w)) h.le
      rw [this, h]
    · intro h
      have := hσ.eq_of_agree_le (agree_StopAt v (RP X w)).symm h.le
      rw [this, h]
  rw [e]
  have hm : Measurable[Fil X v] (fun w => StopAt v (RP X w)) := by
    letI : MeasurableSpace Ω := Fil X v
    refine measurable_pi_lambda _ fun q => ?_
    intro A hA
    exact EthierKurtz.LOC.measurableSet_Fil X (by exact_mod_cast min_le_right q v) hA
  exact hm (hσm (measurableSet_singleton v))
lemma IsRule.measurableSet_le_Fil {σ : (ℚ≥0 → E d) → ℚ≥0} (hσ : IsRule σ)
    (hσm : Measurable σ) {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → E d) (s : ℝ≥0) :
    MeasurableSet[Fil X s] {w | ((σ (RP X w) : ℚ≥0) : ℝ≥0) ≤ s} := by
  have e : {w | ((σ (RP X w) : ℚ≥0) : ℝ≥0) ≤ s} =
      ⋃ v ∈ {v : ℚ≥0 | (v : ℝ≥0) ≤ s}, {w | σ (RP X w) = v} := by
    ext w; simp
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable _) fun v hv =>
    Fil_mono X hv _ (hσ.measurableSet_Fil hσm X v)
end EthierKurtz.LOC
namespace EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
end EthierKurtz.LOC
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.LOC
open EthierKurtz.C1
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
attribute [local instance] Classical.propDecidable
lemma diffusionOperator_congr_pt {a a' : (E d) → ((E d) →L[ℝ] (E d))} {b b' : (E d) → (E d)}
    {f : (E d) → ℝ} {x : E d} (ha : a x = a' x) (hb : b x = b' x) :
    diffusionOperator a b f x = diffusionOperator a' b' f x := by
  unfold diffusionOperator; rw [ha, hb]
section split
variable {Ω : Type*} [MeasurableSpace Ω]
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
lemma mpInc_split (hgb : GB a b) (ha : Measurable a) (hb : Measurable b)
    {X : ℝ≥0 → Ω → E d} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ≥0) (w : Ω) :
    mpInc a b f X s t w = mpInc a b f X (min s c) (min t c) w +
      mpInc a b f X (max s c) (max t c) w := by
  rcases le_total c s with hcs | hsc
  · rw [min_eq_right hcs, min_eq_right (hcs.trans hst), max_eq_left hcs,
      max_eq_left (hcs.trans hst), mpInc_self, zero_add]
  rcases le_total c t with hct | htc
  · rw [min_eq_left hsc, min_eq_right hct, max_eq_right hsc, max_eq_left hct,
      mpInc_add hgb ha hb hX hf hfc]
  · rw [min_eq_left hsc, min_eq_left htc, max_eq_right hsc, max_eq_right htc, mpInc_self,
      add_zero]
lemma mpInc_congr {Ω' : Type*} {X : ℝ≥0 → Ω → E d} {Y : ℝ≥0 → Ω' → E d}
    {a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : (E d) → ℝ} {s t : ℝ≥0} (hst : s ≤ t) {w : Ω} {w' : Ω'}
    (hXY : ∀ u, s ≤ u → u ≤ t → X u w = Y u w')
    (hab : ∀ u, s ≤ u → u ≤ t → a (u, X u w) = a' (u, X u w) ∧ b (u, X u w) = b' (u, X u w)) :
    mpInc a b f X s t w = mpInc a' b' f Y s t w' := by
  have hint : PI (Gf a b f) X s t w = PI (Gf a' b' f) Y s t w' := by
    unfold PI
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by exact_mod_cast hst)] at hu
    have hu1 : s ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans s.2 hu.1)]; exact hu.1
    have hu2 : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have e := hXY _ hu1 hu2
    have h2 := hab _ hu1 hu2
    show diffusionOperator (fun y => a (u.toNNReal, y)) (fun y => b (u.toNNReal, y)) f
        (X u.toNNReal w) = diffusionOperator (fun y => a' (u.toNNReal, y))
          (fun y => b' (u.toNNReal, y)) f (Y u.toNNReal w')
    rw [← e]
    exact diffusionOperator_congr_pt (a := fun y => a (u.toNNReal, y))
      (a' := fun y => a' (u.toNNReal, y)) (b := fun y => b (u.toNNReal, y))
      (b' := fun y => b' (u.toNNReal, y)) h2.1 h2.2
  have e1 := hXY t hst le_rfl
  have e2 := hXY s le_rfl hst
  simp only [mpInc]
  rw [e1, e2, hint]
end split
noncomputable def Wc (v : ℚ≥0) (x : E d) (ζ : ℚ≥0 → E d) (u : ℝ≥0) : E d :=
  x + (ext ζ (u - v) - ext ζ 0)
lemma measurable_Wc (v : ℚ≥0) :
    Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => Wc v z.2.1 z.2.2 z.1) := by
  have he := measurable_ext (d := d)
  have h1 : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => ext z.2.2 (z.1 - (v : ℝ≥0))) := by
    have hp : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => (z.1 - (v : ℝ≥0), z.2.2)) :=
      (measurable_fst.sub_const _).prodMk (measurable_snd.comp measurable_snd)
    have := he.comp hp
    simpa only [Function.comp_def] using this
  have h2 : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => ext z.2.2 0) := by
    have hp : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => ((0 : ℝ≥0), z.2.2)) :=
      measurable_const.prodMk (measurable_snd.comp measurable_snd)
    have := he.comp hp
    simpa only [Function.comp_def] using this
  have h0 : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => z.2.1) :=
    measurable_fst.comp measurable_snd
  exact h0.add (h1.sub h2)
lemma Wc_of_continuous {v : ℚ≥0} {Z : ℝ≥0 → E d} (hZ : Continuous Z) (u : ℝ≥0) :
    Wc v (Z 0) (fun q => Z q) u = Z (u - v) := by
  unfold Wc
  rw [ext_of_continuous hZ]; abel
def GK (a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : ℚ≥0) (ν : Measure (E d)) (κ : Kernel (E d) (ℚ≥0 → E d)) : Prop :=
  IsMarkovKernel κ ∧ ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
    letI : MeasurableSpace Ω' := m'
    ∃ P' : Measure Ω', IsProbabilityMeasure P' ∧ ∃ Z : ℝ≥0 → Ω' → E d,
      (∀ w, Continuous (fun t => Z t w)) ∧
      SolvesTimeInhomogeneousDiffusion (fun z => a' ((v : ℝ≥0) + z.1, z.2))
        (fun z => b' ((v : ℝ≥0) + z.1, z.2)) ν P' Z ∧
      ν ⊗ₘ κ = P'.map (fun w => (Z 0 w, RP Z w))
lemma exists_GK
    {a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (v : ℚ≥0) (ν : Measure (E d)) [IsProbabilityMeasure ν]
    (hex : ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ P' : Measure Ω', IsProbabilityMeasure P' ∧ ∃ Z : ℝ≥0 → Ω' → E d,
        (∀ w, Continuous (fun t => Z t w)) ∧
        SolvesTimeInhomogeneousDiffusion (fun z => a' ((v : ℝ≥0) + z.1, z.2))
          (fun z => b' ((v : ℝ≥0) + z.1, z.2)) ν P' Z) :
    ∃ κ, GK a' b' v ν κ := by
  obtain ⟨Ω', m', P', hP', Z, hZc, hZ⟩ := hex
  let _ := m'
  refine ⟨condDistrib (RP Z) (Z 0) P', inferInstance, Ω', m', P', hP', Z, hZc, hZ, ?_⟩
  rw [← hZ.2.1]
  exact compProd_map_condDistrib (measurable_RP hZ.1).aemeasurable
lemma mpInc_shift {Ω' : Type*}
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : (E d) → ℝ) (Z : ℝ≥0 → Ω' → E d) (v : ℝ≥0) {s0 t0 : ℝ≥0} (hvs : v ≤ s0)
    (hst : s0 ≤ t0) (w : Ω') :
    mpInc a b f (fun u w => Z (u - v) w) s0 t0 w =
      mpInc (fun z => a (v + z.1, z.2)) (fun z => b (v + z.1, z.2)) f Z (s0 - v) (t0 - v) w := by
  have h := EthierKurtz.LOCF.shift_inner a b (fun u w => Z (u - v) w) f v (s0 - v) (t0 - v)
    (tsub_le_tsub_right hst v) w
  simp only [add_tsub_cancel_left] at h
  rw [add_tsub_cancel_of_le hvs, add_tsub_cancel_of_le (hvs.trans hst)] at h
  simp only [mpInc, PI_Gf_eq]
  rw [h]
lemma abs_prod_ite_le {n : ℕ} (h : Fin n → (E d) →ᵇ ℝ) (c : Fin n → Prop) (x : Fin n → E d) :
    |∏ i, (if c i then h i (x i) else 1)| ≤ ∏ i, max ‖h i‖ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
  split_ifs
  · exact ((Real.norm_eq_abs _).symm ▸ (h i).norm_coe_le_norm _).trans (le_max_left _ _)
  · simp
lemma measurable_prod_ite {α : Type*} [MeasurableSpace α] {n : ℕ} (h : Fin n → (E d) →ᵇ ℝ)
    (c : Fin n → Prop) {x : Fin n → α → E d} (hx : ∀ i, Measurable (x i)) :
    Measurable (fun p => ∏ i, (if c i then h i (x i p) else 1)) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  by_cases hc : c i
  · simp only [hc, if_true]; exact (h i).continuous.measurable.comp (hx i)
  · simp only [hc, if_false]; exact measurable_const
lemma cont_ae_zero
    {a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha' : Measurable a') (hb' : Measurable b') (hgb' : GB a' b') (v : ℚ≥0)
    (hgbv : GB (fun z => a' ((v : ℝ≥0) + z.1, z.2)) (fun z => b' ((v : ℝ≥0) + z.1, z.2)))
    {ν : Measure (E d)} [IsProbabilityMeasure ν] {κ : Kernel (E d) (ℚ≥0 → E d)}
    (hκ : GK a' b' v ν κ)
    {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) (hvt : (v : ℝ≥0) ≤ t) {n : ℕ} (rr : Fin n → ℝ≥0)
    (hrr : ∀ i, rr i ≤ s) (h : Fin n → (E d) →ᵇ ℝ) :
    ∀ᵐ x ∂ν, ∫ ζ, mpInc a' b' f (fun u (p : (E d) × (ℚ≥0 → E d)) => Wc v p.1 p.2 u)
        (max s v) t (x, ζ) *
        ∏ i, (if (v : ℝ≥0) < rr i then h i (Wc v x ζ (rr i)) else 1) ∂(κ x) = 0 := by
  obtain ⟨hκM, Ω', m', P', hP', Z, hZc, hZ, hjoint⟩ := hκ
  let _ := m'
  set Y : ℝ≥0 → (E d) × (ℚ≥0 → E d) → E d := fun u p => Wc v p.1 p.2 u with hY
  have hYm : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => Y z.1 z.2) := measurable_Wc v
  set Φ : (E d) × (ℚ≥0 → E d) → ℝ := fun p => mpInc a' b' f Y (max s v) t p *
    ∏ i, (if (v : ℝ≥0) < rr i then h i (Y (rr i) p) else 1) with hΦ
  have hΦm : Measurable Φ := (measurable_mpInc ha' hb' hYm hf _ _).mul
    (measurable_prod_ite h _ fun i => measurable_eval' hYm _)
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := (E d) × (ℚ≥0 → E d)) hgb' hf hfc t
  set B := C * ∏ i, max ‖h i‖ 1 with hB
  have hB0 : 0 ≤ B := mul_nonneg hC0 (Finset.prod_nonneg fun _ _ => by positivity)
  have hΦb : ∀ p, |Φ p| ≤ B := by
    intro p
    simp only [hΦ, abs_mul]
    exact mul_le_mul (hC Y _ _ (max_le hst hvt) le_rfl p) (abs_prod_ite_le h _ _)
      (abs_nonneg _) hC0
  set φ : (E d) → ℝ := fun x => ∫ ζ, Φ (x, ζ) ∂(κ x) with hφ
  have hφm : Measurable φ :=
    (hΦm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hφb : ∀ x, |φ x| ≤ B := by
    intro x
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ fun ζ => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hΦb _
    · simp
  have hzero : φ =ᵐ[ν] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun S _ _ =>
      (integrable_of_bound hφm.aestronglyMeasurable hφb).integrableOn) fun S hS _ => ?_
    have hInd : Measurable (fun x : E d => S.indicator (1 : (E d) → ℝ) x) :=
      measurable_const.indicator hS
    have hint : Integrable (fun p : (E d) × (ℚ≥0 → E d) => S.indicator 1 p.1 * Φ p) (ν ⊗ₘ κ) := by
      refine integrable_of_bound ((hInd.comp measurable_fst).mul hΦm).aestronglyMeasurable
        (C := 1 * B) fun p => ?_
      rw [abs_mul]
      refine mul_le_mul ?_ (hΦb p) (abs_nonneg _) zero_le_one
      by_cases hp : p.1 ∈ S <;> simp [Set.indicator, hp]
    calc ∫ x in S, φ x ∂ν = ∫ x, S.indicator 1 x * φ x ∂ν := by
          rw [← integral_indicator hS]; congr 1; funext x
          by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
      _ = ∫ x, ∫ ζ, S.indicator 1 (x, ζ).1 * Φ (x, ζ) ∂(κ x) ∂ν := by
          congr 1; funext x; simp only [hφ]; rw [integral_const_mul]
      _ = ∫ p, S.indicator 1 p.1 * Φ p ∂(ν ⊗ₘ κ) := (Measure.integral_compProd hint).symm
      _ = ∫ w, S.indicator 1 (Z 0 w) * Φ (Z 0 w, RP Z w) ∂P' := by
          have hm2 : Measurable (fun p : (E d) × (ℚ≥0 → E d) => S.indicator 1 p.1 * Φ p) :=
            (hInd.comp measurable_fst).mul hΦm
          rw [hjoint, integral_map ((measurable_eval' hZ.1 0).prodMk
            (measurable_RP hZ.1)).aemeasurable hm2.aestronglyMeasurable]
      _ = ∫ w, (S.indicator 1 (Z 0 w) *
            ∏ i, (if (v : ℝ≥0) < rr i then h i (Z (rr i - v) w) else 1)) *
            mpInc (fun z => a' ((v : ℝ≥0) + z.1, z.2)) (fun z => b' ((v : ℝ≥0) + z.1, z.2))
              f Z (max s v - v) (t - v) w ∂P' := by
          congr 1; funext w
          have hYZ : ∀ u, Y u (Z 0 w, RP Z w) = Z (u - v) w := fun u =>
            Wc_of_continuous (hZc w) u
          have e1 : mpInc a' b' f Y (max s v) t (Z 0 w, RP Z w) =
              mpInc a' b' f (fun u w => Z (u - v) w) (max s v) t w :=
            mpInc_congr (max_le hst hvt) (fun u _ _ => hYZ u) (fun _ _ _ => ⟨rfl, rfl⟩)
          rw [mpInc_shift a' b' f Z v (le_max_right _ _) (max_le hst hvt)] at e1
          simp only [hΦ, e1, hYZ]
          ring
      _ = 0 := by
          refine hist_general (ha'.comp (measurable_const.add measurable_fst |>.prodMk
              measurable_snd)) (hb'.comp (measurable_const.add measurable_fst |>.prodMk
              measurable_snd)) hgbv hZ hf hfc (tsub_le_tsub_right (max_le hst hvt) _) ?_
            (K := 1 * ∏ i, max ‖h i‖ 1) fun w => ?_
          · refine Measurable.stronglyMeasurable ?_
            letI : MeasurableSpace Ω' := Fil Z (max s v - v)
            refine Measurable.mul ?_ (measurable_prod_ite h _ fun i => ?_)
            · refine hInd.comp ?_
              intro A hA
              exact measurableSet_Fil Z bot_le hA
            · intro A hA
              exact measurableSet_Fil Z (tsub_le_tsub_right ((hrr i).trans (le_max_left _ _)) _) hA
          · rw [abs_mul]
            refine mul_le_mul ?_ (abs_prod_ite_le h _ _) (abs_nonneg _) zero_le_one
            by_cases hp : Z 0 w ∈ S <;> simp [Set.indicator, hp]
  filter_upwards [hzero] with x hx
  exact hx
section rlaw
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def rlaw (P : Measure Ω) (X : ℝ≥0 → Ω → E d) (τ : Ω → ℚ≥0) (v : ℚ≥0) :
    Measure (E d) :=
  if P {w | τ w = v} = 0 then Measure.dirac 0
  else (P {w | τ w = v})⁻¹ • (P.restrict {w | τ w = v}).map (X v)
lemma rlaw_prob (P : Measure Ω) [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E d} {v : ℚ≥0} (hXv : Measurable (X v))
    {τ : Ω → ℚ≥0} (hτ : Measurable τ) : IsProbabilityMeasure (rlaw P X τ v) := by
  unfold rlaw
  split_ifs with h
  · infer_instance
  · constructor
    rw [Measure.smul_apply, Measure.map_apply hXv MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)
lemma ae_of_ae_rlaw (P : Measure Ω) [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E d} {v : ℚ≥0} (hXv : Measurable (X v))
    {τ : Ω → ℚ≥0} (hτ : Measurable τ) {p : (E d) → Prop} (h : ∀ᵐ x ∂(rlaw P X τ v), p x) :
    ∀ᵐ w ∂P, τ w = v → p (X v w) := by
  have hS : MeasurableSet {w | τ w = v} := hτ (measurableSet_singleton v)
  unfold rlaw at h
  split_ifs at h with h0
  · rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) h0
    simp only [Set.mem_setOf_eq, _root_.not_imp] at hw
    exact hw.1
  · have h1 : (P {w | τ w = v})⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
    rw [Measure.ae_ennreal_smul_measure_iff h1] at h
    exact (ae_restrict_iff' hS).1 (ae_of_ae_map hXv.aemeasurable h)
end rlaw
lemma integral_fst_compProd {Ω : Type*} [MeasurableSpace Ω] {β : Type*} [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : Kernel Ω β) [IsMarkovKernel K]
    {g : Ω → ℝ} (hg : Measurable g) :
    ∫ p, g p.1 ∂(P ⊗ₘ K) = ∫ w, g w ∂P := by
  rw [← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
  congr 1
  exact Measure.fst_compProd P K
section glue
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def glue (τ : Ω → ℚ≥0) (X : ℝ≥0 → Ω → E d) (u : ℝ≥0)
    (p : Ω × (ℚ≥0 → E d)) : E d :=
  if u ≤ ((τ p.1 : ℚ≥0) : ℝ≥0) then X u p.1 else Wc (τ p.1) (X (τ p.1) p.1) p.2 u
lemma glue_of_le (τ : Ω → ℚ≥0) (X : ℝ≥0 → Ω → E d) {u : ℝ≥0} {p : Ω × (ℚ≥0 → E d)}
    (hu : u ≤ τ p.1) : glue τ X u p = X u p.1 := by
  unfold glue; rw [if_pos hu]
lemma Wc_self (v : ℚ≥0) (x : E d) (ζ : ℚ≥0 → E d) : Wc v x ζ v = x := by
  unfold Wc; simp
lemma glue_of_ge (τ : Ω → ℚ≥0) (X : ℝ≥0 → Ω → E d) {u : ℝ≥0} {p : Ω × (ℚ≥0 → E d)}
    (hu : (τ p.1 : ℝ≥0) ≤ u) : glue τ X u p = Wc (τ p.1) (X (τ p.1) p.1) p.2 u := by
  unfold glue
  split_ifs with h
  · have : u = τ p.1 := le_antisymm h hu
    rw [this, Wc_self]
  · rfl
lemma Wc_continuous (v : ℚ≥0) (x : E d) (ζ : ℚ≥0 → E d) : Continuous (Wc v x ζ) := by
  unfold Wc
  exact continuous_const.add (((ext_continuous _).comp
    (continuous_id.sub continuous_const)).sub continuous_const)
lemma glue_continuous (τ : Ω → ℚ≥0) {X : ℝ≥0 → Ω → E d} (hXc : ∀ w, Continuous (fun t => X t w))
    (p : Ω × (ℚ≥0 → E d)) : Continuous (fun u => glue τ X u p) := by
  unfold glue
  refine Continuous.if_le (hXc p.1) (Wc_continuous _ _ _) continuous_id continuous_const ?_
  intro u hu
  rw [hu, Wc_self]
lemma measurable_glue {τ : Ω → ℚ≥0} (hτ : Measurable τ) {X : ℝ≥0 → Ω → E d}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) :
    Measurable (fun z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) => glue τ X z.1 z.2) := by
  have hτr : Measurable (fun w => ((τ w : ℚ≥0) : ℝ≥0)) :=
    (measurable_of_countable (fun q : ℚ≥0 => (q : ℝ≥0))).comp hτ
  have hS : MeasurableSet {z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) | z.1 ≤ ((τ z.2.1 : ℚ≥0) : ℝ≥0)} :=
    measurableSet_le measurable_fst (hτr.comp (measurable_fst.comp measurable_snd))
  have h1 : Measurable (fun z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) => X z.1 z.2.1) :=
    hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) =>
      Wc (τ z.2.1) (X (τ z.2.1) z.2.1) z.2.2 z.1) := by
    have hF : Measurable (fun y : (ℝ≥0 × (Ω × (ℚ≥0 → E d))) × ℚ≥0 =>
        Wc y.2 (X y.2 y.1.2.1) y.1.2.2 y.1.1) := by
      refine measurable_from_prod_countable_left fun v => ?_
      have hp : Measurable (fun z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) =>
          (z.1, (X v z.2.1, z.2.2))) :=
        measurable_fst.prodMk (((measurable_eval' hX v).comp (measurable_fst.comp
          measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
      have := (measurable_Wc (d := d) v).comp hp
      simpa only [Function.comp_def] using this
    have := hF.comp (measurable_id.prodMk (hτ.comp (measurable_fst.comp measurable_snd)))
    simpa only [Function.comp_def, id] using this
  unfold glue
  exact Measurable.ite hS h1 h2
noncomputable def gkernel (κ : ℚ≥0 → Kernel (E d) (ℚ≥0 → E d)) {τ : Ω → ℚ≥0}
    (hτ : Measurable τ) {X : ℝ≥0 → Ω → E d}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) : Kernel Ω (ℚ≥0 → E d) where
  toFun w := κ (τ w) (X (τ w) w)
  measurable' := by
    have hτr : Measurable (fun w => ((τ w : ℚ≥0) : ℝ≥0)) :=
      (measurable_of_countable (fun q : ℚ≥0 => (q : ℝ≥0))).comp hτ
    have hXτ : Measurable (fun w => X (τ w) w) := hX.comp (hτr.prodMk measurable_id)
    have hF : Measurable (fun p : (E d) × ℚ≥0 => κ p.2 p.1) :=
      measurable_from_prod_countable_left fun v => (κ v).measurable
    exact hF.comp (hXτ.prodMk hτ)
lemma gkernel_apply (κ : ℚ≥0 → Kernel (E d) (ℚ≥0 → E d)) {τ : Ω → ℚ≥0}
    (hτ : Measurable τ) {X : ℝ≥0 → Ω → E d}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (w : Ω) :
    gkernel κ hτ hX w = κ (τ w) (X (τ w) w) := rfl
instance gkernel_markov (κ : ℚ≥0 → Kernel (E d) (ℚ≥0 → E d)) [∀ v, IsMarkovKernel (κ v)]
    {τ : Ω → ℚ≥0} (hτ : Measurable τ) {X : ℝ≥0 → Ω → E d}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) : IsMarkovKernel (gkernel κ hτ hX) :=
  ⟨fun w => by rw [gkernel_apply]; infer_instance⟩
end glue
theorem patching
    {a a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Measurable a) (hb : Measurable b) (ha' : Measurable a') (hb' : Measurable b')
    (hgb : GB a b) (hgb' : GB a' b')
    (hgbv : ∀ v : ℚ≥0, GB (fun z => a' ((v : ℝ≥0) + z.1, z.2)) (fun z => b' ((v : ℝ≥0) + z.1, z.2)))
    (x0 : E d) (r : ℝ) (K : ℚ≥0)
    (hagree : ∀ u : ℝ≥0, u ≤ K → ∀ x, dist x x0 < r → a' (u, x) = a (u, x) ∧ b' (u, x) = b (u, x))
    (hexist : ∀ (v : ℚ≥0) (ν : Measure (E d)), IsProbabilityMeasure ν →
      ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
        letI : MeasurableSpace Ω' := m'
        ∃ P' : Measure Ω', IsProbabilityMeasure P' ∧ ∃ Z : ℝ≥0 → Ω' → E d,
          (∀ w, Continuous (fun t => Z t w)) ∧
          SolvesTimeInhomogeneousDiffusion (fun z => a' ((v : ℝ≥0) + z.1, z.2))
            (fun z => b' ((v : ℝ≥0) + z.1, z.2)) ν P' Z)
    (σ : (ℚ≥0 → E d) → ℚ≥0) (hσm : Measurable σ) (hσ : IsRule σ) (hσK : ∀ π, σ π ≤ K)
    {ρ : Measure (E d)} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → E d) (hXc : ∀ w, Continuous (fun t => X t w))
    (hX : SolvesTimeInhomogeneousDiffusion a b ρ P X)
    (hreg : ∀ᵐ w ∂P, ∀ u : ℝ≥0, u ≤ σ (RP X w) → dist (X u w) x0 < r) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ P' : Measure Ω', IsProbabilityMeasure P' ∧ ∃ W : ℝ≥0 → Ω' → E d,
        (∀ w, Continuous (fun t => W t w)) ∧ SolvesTimeInhomogeneousDiffusion a' b' ρ P' W ∧
        P'.map (fun w => Stop σ (RP W w)) = P.map (fun w => Stop σ (RP X w)) := by
  obtain ⟨τ, hτdef⟩ : ∃ τ : Ω → ℚ≥0, τ = fun w => σ (RP X w) := ⟨_, rfl⟩
  have hτw : ∀ w, σ (RP X w) = τ w := fun w => by rw [hτdef]
  have hXm := hX.1
  have hτm : Measurable τ := by rw [hτdef]; exact hσm.comp (measurable_RP hXm)
  have hτr : Measurable (fun w => ((τ w : ℚ≥0) : ℝ≥0)) :=
    (measurable_of_countable (fun q : ℚ≥0 => (q : ℝ≥0))).comp hτm
  have hτF : ∀ v : ℚ≥0, MeasurableSet[Fil X v] {w | τ w = v} := by
    intro v; rw [hτdef]; exact hσ.measurableSet_Fil hσm X v
  have hτK : ∀ w, τ w ≤ K := fun w => by rw [← hτw]; exact hσK _
  have hν : ∀ v, IsProbabilityMeasure (rlaw P X τ v) := fun v =>
    rlaw_prob P (measurable_eval' hXm _) hτm
  choose κ hκ using fun v => @exists_GK d a' b' v (rlaw P X τ v) (hν v) (hexist v _ (hν v))
  have hκM : ∀ v, IsMarkovKernel (κ v) := fun v => (hκ v).1
  obtain ⟨Kg, hKg⟩ : ∃ Kg : Kernel Ω (ℚ≥0 → E d), Kg = gkernel κ hτm hXm := ⟨_, rfl⟩
  have hKgM : IsMarkovKernel Kg := by rw [hKg]; exact gkernel_markov κ hτm hXm
  have hKw : ∀ w, Kg w = κ (τ w) (X (τ w) w) := by intro w; rw [hKg]; rfl
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ≥0 → Ω × (ℚ≥0 → E d) → E d, W = glue τ X := ⟨_, rfl⟩
  have hWm : Measurable (fun z : ℝ≥0 × (Ω × (ℚ≥0 → E d)) => W z.1 z.2) := by
    rw [hWdef]; exact measurable_glue hτm hXm
  have hWX : ∀ p : Ω × (ℚ≥0 → E d), ∀ u : ℝ≥0, u ≤ τ p.1 → W u p = X u p.1 := by
    intro p u hu; rw [hWdef]; exact glue_of_le τ X hu
  have hWc : ∀ p : Ω × (ℚ≥0 → E d), ∀ u : ℝ≥0, (τ p.1 : ℝ≥0) ≤ u →
      W u p = Wc (τ p.1) (X (τ p.1) p.1) p.2 u := by
    intro p u hu; rw [hWdef]; exact glue_of_ge τ X hu
  have hWcont : ∀ p, Continuous (fun u => W u p) := by
    intro p; rw [hWdef]; exact glue_continuous τ hXc p
  have hσW : ∀ p : Ω × (ℚ≥0 → E d), σ (RP W p) = τ p.1 := by
    intro p
    rw [← hτw]
    apply hσ.eq_of_agree
    intro q hq
    exact (hWX p q (by rw [← hτw]; exact_mod_cast hq)).symm
  have hstop : ∀ p : Ω × (ℚ≥0 → E d), Stop σ (RP W p) = Stop σ (RP X p.1) := by
    intro p; funext q
    simp only [Stop, RP]
    rw [hσW p, hτw]
    exact hWX p _ (by exact_mod_cast min_le_right _ _)
  have hfst : (P ⊗ₘ Kg).map Prod.fst = P := Measure.fst_compProd P Kg
  refine ⟨Ω × (ℚ≥0 → E d), inferInstance, P ⊗ₘ Kg, inferInstance, W, hWcont,
    ⟨hWm, ?_, ?_⟩, ?_⟩
  · have : W 0 = (X 0) ∘ Prod.fst := funext fun p => hWX p 0 bot_le
    rw [this, ← Measure.map_map (measurable_eval' hXm 0) measurable_fst, hfst]
    exact hX.2.1
  swap
  · have : (fun p => Stop σ (RP W p)) = (fun w => Stop σ (RP X w)) ∘ Prod.fst := funext hstop
    have hm : Measurable (fun w => Stop σ (RP X w)) := (measurable_Stop hσm).comp (measurable_RP hXm)
    rw [this, ← Measure.map_map hm measurable_fst, hfst]
  intro f hf hfc s t hst n rr hrr h
  show ∫ p, mpInc a' b' f W s t p * ∏ i, h i (W (rr i) p) ∂(P ⊗ₘ Kg) = 0
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Ω × (ℚ≥0 → E d)) hgb' hf hfc (max t (K : ℝ≥0))
  set Bh : ℝ := ∏ i, ‖h i‖ with hBh
  have hBh0 : 0 ≤ Bh := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hHb : ∀ {α : Type} (Y : ℝ≥0 → α → E d) (p : α), |∏ i, h i (Y (rr i) p)| ≤ Bh := by
    intro α Y p
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      fun i _ => (Real.norm_eq_abs _).symm ▸ (h i).norm_coe_le_norm _
  have hHm : Measurable (fun p : Ω × (ℚ≥0 → E d) => ∏ i, h i (W (rr i) p)) :=
    Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp (measurable_eval' hWm _)
  have hτ1 : Measurable (fun p : Ω × (ℚ≥0 → E d) => ((τ p.1 : ℚ≥0) : ℝ≥0)) :=
    hτr.comp measurable_fst
  have hsplit : ∀ p : Ω × (ℚ≥0 → E d), mpInc a' b' f W s t p =
      mpInc a' b' f W (min s (τ p.1)) (min t (τ p.1)) p +
        mpInc a' b' f W (max s (τ p.1)) (max t (τ p.1)) p :=
    fun p => mpInc_split hgb' ha' hb' hWm hf hfc hst _ p
  have hint : ∀ (α β : Ω × (ℚ≥0 → E d) → ℝ≥0), Measurable α → Measurable β →
      (∀ p, α p ≤ β p) → (∀ p, β p ≤ max t (K : ℝ≥0)) →
      Integrable (fun p => mpInc a' b' f W (α p) (β p) p * ∏ i, h i (W (rr i) p)) (P ⊗ₘ Kg) := by
    intro α β hα hβ hαβ hβt
    refine integrable_of_bound (C := C * Bh)
      ((measurable_mpInc_var hgb' ha' hb' hWm hf hfc hα hβ).mul hHm).aestronglyMeasurable
      fun p => ?_
    rw [abs_mul]
    exact mul_le_mul (hC W _ _ (hαβ p) (hβt p) p) (hHb W p) (abs_nonneg _) hC0
  have hτK' : ∀ p : Ω × (ℚ≥0 → E d), ((τ p.1 : ℚ≥0) : ℝ≥0) ≤ K := fun p => by
    exact_mod_cast hτK p.1
  simp_rw [hsplit, add_mul]
  rw [integral_add (hint _ _ (measurable_const.min hτ1) (measurable_const.min hτ1)
      (fun p => min_le_min_right _ hst) (fun p => (min_le_left _ _).trans (le_max_left _ _)))
    (hint _ _ (measurable_const.max hτ1) (measurable_const.max hτ1)
      (fun p => max_le_max_right _ hst) (fun p => max_le (le_max_left _ _)
        ((hτK' p).trans (le_max_right _ _))))]
  have part1 : ∫ p, mpInc a' b' f W (min s (τ p.1)) (min t (τ p.1)) p *
      ∏ i, h i (W (rr i) p) ∂(P ⊗ₘ Kg) = 0 := by
    set G : Ω → ℝ := fun w => {w | s < ((τ w : ℚ≥0) : ℝ≥0)}.indicator 1 w *
      ∏ i, h i (X (rr i) w) with hG
    set F1 : Ω → ℝ := fun w => mpInc a' b' f X (min s (τ w)) (min t (τ w)) w * G w with hF1
    have hSm : MeasurableSet[Fil X s] {w | s < ((τ w : ℚ≥0) : ℝ≥0)} := by
      have := (hσ.measurableSet_le_Fil hσm X s).compl
      simp only [hτw] at this
      convert this using 1
      ext w; simp
    have hGF : StronglyMeasurable[Fil X s] G := by
      refine Measurable.stronglyMeasurable ?_
      letI : MeasurableSpace Ω := Fil X s
      refine Measurable.mul (measurable_const.indicator hSm) ?_
      refine Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp ?_
      intro A hA
      exact measurableSet_Fil X (hrr i) hA
    have hGb : ∀ w, |G w| ≤ 1 * Bh := by
      intro w
      simp only [hG, abs_mul]
      refine mul_le_mul ?_ (hHb X w) (abs_nonneg _) zero_le_one
      by_cases hw : s < ((τ w : ℚ≥0) : ℝ≥0) <;> simp [Set.indicator, hw]
    have hGm : Measurable G := (hGF.mono (Fil_le hXm s)).measurable
    have hF1m : Measurable F1 :=
      (measurable_mpInc_var hgb' ha' hb' hXm hf hfc (measurable_const.min hτr)
        (measurable_const.min hτr)).mul hGm
    have hpt : ∀ p : Ω × (ℚ≥0 → E d),
        mpInc a' b' f W (min s (τ p.1)) (min t (τ p.1)) p * ∏ i, h i (W (rr i) p) = F1 p.1 := by
      intro p
      simp only [hF1, hG]
      by_cases hs : ((τ p.1 : ℚ≥0) : ℝ≥0) ≤ s
      · rw [min_eq_right hs, min_eq_right (hs.trans hst), mpInc_self, mpInc_self]; ring
      · push_neg at hs
        rw [Set.indicator_of_mem (show p.1 ∈ {w | s < ((τ w : ℚ≥0) : ℝ≥0)} from hs),
          Pi.one_apply, one_mul]
        have hH : ∏ i, h i (W (rr i) p) = ∏ i, h i (X (rr i) p.1) :=
          Finset.prod_congr rfl fun i _ => by rw [hWX p _ ((hrr i).trans hs.le)]
        rw [hH]
        congr 1
        exact mpInc_congr (min_le_min_right _ hst) (fun u _ hu => hWX p u (hu.trans
          (min_le_right _ _))) (fun _ _ _ => ⟨rfl, rfl⟩)
    have hae : F1 =ᵐ[P] fun w => G w * mpInc a b f X (min s (τ w)) (min t (τ w)) w := by
      filter_upwards [hreg] with w hw
      simp only [hF1]
      rw [mul_comm]
      congr 1
      by_cases hs : ((τ w : ℚ≥0) : ℝ≥0) ≤ min t (τ w)
      · refine mpInc_congr (min_le_min_right _ hst) (fun u _ _ => rfl) fun u _ hu => ?_
        have hut : u ≤ τ w := hu.trans (min_le_right _ _)
        have hd : dist (X u w) x0 < r := hw u (by rw [hτw]; exact hut)
        exact hagree u (hut.trans (by exact_mod_cast hτK w)) _ hd
      · refine mpInc_congr (min_le_min_right _ hst) (fun u _ _ => rfl) fun u _ hu => ?_
        have hut : u ≤ τ w := hu.trans (min_le_right _ _)
        have hd : dist (X u w) x0 < r := hw u (by rw [hτw]; exact hut)
        exact hagree u (hut.trans (by exact_mod_cast hτK w)) _ hd
    calc _ = ∫ p, F1 p.1 ∂(P ⊗ₘ Kg) := integral_congr_ae (ae_of_all _ hpt)
      _ = ∫ w, F1 w ∂P := integral_fst_compProd P Kg hF1m
      _ = ∫ w, G w * mpInc a b f X (min s (τ w)) (min t (τ w)) w ∂P := integral_congr_ae hae
      _ = 0 := optional_stopping ha hb hgb hX hf hfc hst hGF hGb τ hτF
  have part2 : ∫ p, mpInc a' b' f W (max s (τ p.1)) (max t (τ p.1)) p *
      ∏ i, h i (W (rr i) p) ∂(P ⊗ₘ Kg) = 0 := by
    rw [Measure.integral_compProd (hint _ _ (measurable_const.max hτ1) (measurable_const.max hτ1)
      (fun p => max_le_max_right _ hst) (fun p => max_le (le_max_left _ _)
        ((hτK' p).trans (le_max_right _ _))))]
    refine integral_eq_zero_of_ae ?_
    have key : ∀ v : ℚ≥0, ∀ᵐ w ∂P, τ w = v → ∫ ζ, mpInc a' b' f W (max s (τ (w, ζ).1))
        (max t (τ (w, ζ).1)) (w, ζ) * ∏ i, h i (W (rr i) (w, ζ)) ∂(Kg w) = 0 := by
      intro v
      by_cases hvt : t ≤ (v : ℝ≥0)
      · refine ae_of_all _ fun w hτv => ?_
        refine integral_eq_zero_of_ae (ae_of_all _ fun ζ => ?_)
        simp only [hτv, max_eq_right hvt, max_eq_right (hst.trans hvt), mpInc_self, zero_mul,
          Pi.zero_apply]
      push_neg at hvt
      have hca := cont_ae_zero ha' hb' hgb' v (hgbv v) (hκ v) hf hfc hst hvt.le rr hrr h
      have hca' := ae_of_ae_rlaw P (measurable_eval' hXm (v : ℝ≥0)) hτm hca
      filter_upwards [hca'] with w hw hτv
      specialize hw hτv
      rw [hKw w]
      have hpt : ∀ ζ, mpInc a' b' f W (max s (τ (w, ζ).1)) (max t (τ (w, ζ).1)) (w, ζ) *
          ∏ i, h i (W (rr i) (w, ζ)) =
          (∏ i, (if (v : ℝ≥0) < rr i then 1 else h i (X (rr i) w))) *
          (mpInc a' b' f (fun u (p : (E d) × (ℚ≥0 → E d)) => Wc v p.1 p.2 u)
            (max s v) t (X v w, ζ) *
            ∏ i, (if (v : ℝ≥0) < rr i then h i (Wc v (X v w) ζ (rr i)) else 1)) := by
        intro ζ
        have hWv : ∀ u : ℝ≥0, (v : ℝ≥0) ≤ u → W u (w, ζ) = Wc v (X v w) ζ u := by
          intro u hu
          have := hWc (w, ζ) u (by simpa [hτv] using hu)
          simpa [hτv] using this
        have e1 : mpInc a' b' f W (max s (τ (w, ζ).1)) (max t (τ (w, ζ).1)) (w, ζ) =
            mpInc a' b' f (fun u (p : (E d) × (ℚ≥0 → E d)) => Wc v p.1 p.2 u)
              (max s v) t (X v w, ζ) := by
          simp only [hτv, max_eq_left hvt.le]
          exact mpInc_congr (max_le hst hvt.le)
            (fun u hu _ => hWv u ((le_max_right _ _).trans hu)) (fun _ _ _ => ⟨rfl, rfl⟩)
        have e2 : ∏ i, h i (W (rr i) (w, ζ)) =
            (∏ i, (if (v : ℝ≥0) < rr i then 1 else h i (X (rr i) w))) *
            ∏ i, (if (v : ℝ≥0) < rr i then h i (Wc v (X v w) ζ (rr i)) else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : (v : ℝ≥0) < rr i
          · simp only [hi, if_true, one_mul]; rw [hWv _ hi.le]
          · simp only [hi, if_false, mul_one]
            push_neg at hi
            rw [hWX (w, ζ) _ (by simpa [hτv] using hi)]
        rw [e1, e2]; ring
      rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul, hτv, hw, mul_zero]
    filter_upwards [ae_all_iff.2 key] with w hw
    exact hw (τ w) rfl
  rw [part1, part2, add_zero]
end EthierKurtz.LOC
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
attribute [local instance] Classical.propDecidable
noncomputable def rho (r : ℝ) (i : ℕ) : ℝ := r / 2 * (1 - (1 / 2 : ℝ) ^ (i + 2))
lemma rho_succ_sub (r : ℝ) (i : ℕ) : rho r (i + 1) - rho r i = r / 2 * (1 / 2) ^ (i + 3) := by
  unfold rho; ring
lemma rho_mono {r : ℝ} (hr : 0 ≤ r) {i j : ℕ} (hij : i ≤ j) : rho r i ≤ rho r j := by
  unfold rho
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2) ^ (i + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith
lemma rho_zero (r : ℝ) : rho r 0 = 3 * r / 8 := by unfold rho; ring
lemma rho_le {r : ℝ} (hr : 0 ≤ r) (i : ℕ) : rho r i ≤ r / 2 := by
  unfold rho
  have : 0 ≤ (1 / 2 : ℝ) ^ (i + 2) := by positivity
  nlinarith
def cross (x0 : E d) (r : ℝ) (i : ℕ) (q : ℚ≥0) (π : ℚ≥0 → E d) : Prop :=
  ∃ q' ≤ q, rho r i < dist (π q') x0
def gp (m k : ℕ) : ℚ≥0 := (k : ℚ≥0) / (m + 1)
lemma gp_mono (m : ℕ) {k l : ℕ} (h : k ≤ l) : gp m k ≤ gp m l := by
  unfold gp; gcongr
noncomputable def gi (x0 : E d) (r : ℝ) (K : ℚ≥0) (m : ℕ → ℕ) (i : ℕ) (π : ℚ≥0 → E d) : ℚ≥0 :=
  if h : ∃ k, cross x0 r i (gp (m i) k) π then min K (gp (m i) (Nat.find h)) else K
def good (x0 : E d) (r : ℝ) (K : ℚ≥0) (m : ℕ → ℕ) (i : ℕ) (π : ℚ≥0 → E d) : Prop :=
  ¬ ∃ q' ≤ gi x0 r K m i π, rho r (i + 1) < dist (π q') x0
noncomputable def rule (x0 : E d) (r : ℝ) (K : ℚ≥0) (m : ℕ → ℕ) (π : ℚ≥0 → E d) : ℚ≥0 :=
  if h : ∃ i, good x0 r K m i π then gi x0 r K m (Nat.find h) π else K
section
variable (x0 : E d) (r : ℝ) (K : ℚ≥0) (m : ℕ → ℕ)
lemma gi_le (i : ℕ) (π : ℚ≥0 → E d) : gi x0 r K m i π ≤ K := by
  unfold gi; split_ifs <;> simp
lemma rule_le (π : ℚ≥0 → E d) : rule x0 r K m π ≤ K := by
  unfold rule; split_ifs
  · exact gi_le x0 r K m _ π
  · exact le_rfl
lemma gi_le_iff (i : ℕ) (π : ℚ≥0 → E d) (q : ℚ≥0) :
    gi x0 r K m i π ≤ q ↔ K ≤ q ∨ ∃ k, gp (m i) k ≤ q ∧ cross x0 r i (gp (m i) k) π := by
  unfold gi
  split_ifs with h
  · constructor
    · intro hq
      rcases min_le_iff.1 hq with hq | hq
      · exact Or.inl hq
      · exact Or.inr ⟨_, hq, Nat.find_spec h⟩
    · rintro (hq | ⟨k, hk, hc⟩)
      · exact (min_le_left _ _).trans hq
      · exact (min_le_right _ _).trans ((gp_mono _ (Nat.find_min' h hc)).trans hk)
  · constructor
    · exact Or.inl
    · rintro (hq | ⟨k, -, hc⟩)
      · exact hq
      · exact absurd ⟨k, hc⟩ h
lemma cross_congr {i : ℕ} {q q1 : ℚ≥0} {π π' : ℚ≥0 → E d} (h : AgreeOn q π π') (hq : q1 ≤ q) :
    cross x0 r i q1 π ↔ cross x0 r i q1 π' := by
  unfold cross
  constructor
  · rintro ⟨q', hq', hd⟩; exact ⟨q', hq', by rwa [← h q' (hq'.trans hq)]⟩
  · rintro ⟨q', hq', hd⟩; exact ⟨q', hq', by rwa [h q' (hq'.trans hq)]⟩
lemma gi_isRule (i : ℕ) : IsRule (gi x0 r K m i) := by
  intro q π π' h
  rw [gi_le_iff, gi_le_iff]
  constructor
  · rintro (hq | ⟨k, hk, hc⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨k, hk, (cross_congr x0 r h hk).1 hc⟩
  · rintro (hq | ⟨k, hk, hc⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨k, hk, (cross_congr x0 r h hk).2 hc⟩
lemma good_congr {i : ℕ} {q : ℚ≥0} {π π' : ℚ≥0 → E d} (h : AgreeOn q π π')
    (hq : gi x0 r K m i π ≤ q) : good x0 r K m i π ↔ good x0 r K m i π' := by
  have he := (gi_isRule x0 r K m i).eq_of_agree_le h hq
  unfold good
  rw [he]
  constructor
  · rintro hn ⟨q', hq', hd⟩; exact hn ⟨q', hq', by rwa [h q' (hq'.trans hq)]⟩
  · rintro hn ⟨q', hq', hd⟩; exact hn ⟨q', hq', by rwa [← h q' (hq'.trans hq)]⟩
lemma gi_mono_good {r : ℝ} (hr : 0 ≤ r) {i j : ℕ} {π : ℚ≥0 → E d}
    (hg : good x0 r K m i π) (hij : i ≤ j) : gi x0 r K m i π ≤ gi x0 r K m j π := by
  by_contra hlt
  push_neg at hlt
  have hjK : gi x0 r K m j π < K := lt_of_lt_of_le hlt (gi_le x0 r K m i π)
  have hc : cross x0 r j (gi x0 r K m j π) π := by
    unfold gi at hjK ⊢
    split_ifs at hjK ⊢ with h
    · rw [min_eq_right (le_of_not_ge fun h' => by rw [min_eq_left h'] at hjK; exact lt_irrefl _ hjK)]
      exact Nat.find_spec h
    · exact absurd hjK (lt_irrefl _)
  obtain ⟨q', hq', hd⟩ := hc
  rcases eq_or_lt_of_le hij with rfl | hij'
  · exact lt_irrefl _ hlt
  exact hg ⟨q', hq'.trans hlt.le, lt_of_le_of_lt (rho_mono hr (by omega)) hd⟩
lemma rule_le_iff {r : ℝ} (hr : 0 ≤ r) (π : ℚ≥0 → E d) (q : ℚ≥0) :
    rule x0 r K m π ≤ q ↔ K ≤ q ∨ ∃ i, good x0 r K m i π ∧ gi x0 r K m i π ≤ q := by
  unfold rule
  split_ifs with h
  · constructor
    · intro hq; exact Or.inr ⟨_, Nat.find_spec h, hq⟩
    · rintro (hq | ⟨i, hi, hq⟩)
      · exact (gi_le x0 r K m _ π).trans hq
      · exact (gi_mono_good x0 K m hr (Nat.find_spec h) (Nat.find_min' h hi)).trans hq
  · constructor
    · exact Or.inl
    · rintro (hq | ⟨i, hi, -⟩)
      · exact hq
      · exact absurd ⟨i, hi⟩ h
lemma rule_isRule {r : ℝ} (hr : 0 ≤ r) : IsRule (rule x0 r K m) := by
  intro q π π' h
  rw [rule_le_iff x0 K m hr, rule_le_iff x0 K m hr]
  constructor
  · rintro (hq | ⟨i, hi, hq⟩)
    · exact Or.inl hq
    · refine Or.inr ⟨i, (good_congr x0 r K m h hq).1 hi, ?_⟩
      rwa [(gi_isRule x0 r K m i).eq_of_agree_le h hq]
  · rintro (hq | ⟨i, hi, hq⟩)
    · exact Or.inl hq
    · refine Or.inr ⟨i, (good_congr x0 r K m h.symm hq).1 hi, ?_⟩
      rwa [(gi_isRule x0 r K m i).eq_of_agree_le h.symm hq]
lemma measurableSet_cross (i : ℕ) (q : ℚ≥0) :
    MeasurableSet {π : ℚ≥0 → E d | cross x0 r i q π} := by
  have : {π : ℚ≥0 → E d | cross x0 r i q π} =
      ⋃ q' ∈ {q' : ℚ≥0 | q' ≤ q}, {π | rho r i < dist (π q') x0} := by
    ext π; simp [cross]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun q' _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply q').dist measurable_const)
lemma measurable_gi (i : ℕ) : Measurable (gi (d := d) x0 r K m i) := by
  refine measurable_of_le_sets fun q => ?_
  have : {π : ℚ≥0 → E d | gi x0 r K m i π ≤ q} =
      {_π | K ≤ q} ∪ ⋃ k, ({_π | gp (m i) k ≤ q} ∩ {π | cross x0 r i (gp (m i) k) π}) := by
    ext π; simp [gi_le_iff]
  rw [this]
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter (measurableSet_cross x0 r i _))
lemma measurableSet_good (i : ℕ) : MeasurableSet {π : ℚ≥0 → E d | good x0 r K m i π} := by
  have : {π : ℚ≥0 → E d | good x0 r K m i π} =
      ⋂ v : ℚ≥0, ({π | gi x0 r K m i π = v}ᶜ ∪
        ⋂ q' ∈ {q' : ℚ≥0 | q' ≤ v}, {π | dist (π q') x0 ≤ rho r (i + 1)}) := by
    ext π
    simp only [good, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    constructor
    · intro hg v
      by_cases hv : gi x0 r K m i π = v
      · right; intro q' hq'; push_neg at hg; exact hg q' (hv ▸ hq')
      · left; exact hv
    · intro h ⟨q', hq', hd⟩
      rcases h _ with h | h
      · exact h rfl
      · exact absurd (h q' hq') (not_le.2 hd)
  rw [this]
  refine MeasurableSet.iInter fun v => (((measurable_gi x0 r K m i)
    (measurableSet_singleton v)).compl).union ?_
  exact MeasurableSet.biInter (Set.to_countable _) fun q' _ =>
    measurableSet_le ((measurable_pi_apply q').dist measurable_const) measurable_const
lemma measurable_rule {r : ℝ} (hr : 0 ≤ r) : Measurable (rule (d := d) x0 r K m) := by
  refine measurable_of_le_sets fun q => ?_
  have : {π : ℚ≥0 → E d | rule x0 r K m π ≤ q} =
      {_π | K ≤ q} ∪ ⋃ i, ({π | good x0 r K m i π} ∩ {π | gi x0 r K m i π ≤ q}) := by
    ext π; simp [rule_le_iff x0 K m hr]
  rw [this]
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun i =>
    (measurableSet_good x0 r K m i).inter (measurable_gi x0 r K m i (MeasurableSet.of_discrete : MeasurableSet (Set.Iic q))))
lemma rule_inball {r : ℝ} (hr : 0 ≤ r) {π : ℚ≥0 → E d} (h : ∃ i, good x0 r K m i π)
    {q : ℚ≥0} (hq : q ≤ rule x0 r K m π) : dist (π q) x0 ≤ r / 2 := by
  unfold rule at hq
  rw [dif_pos h] at hq
  obtain ⟨i, hi⟩ : ∃ i, Nat.find h = i := ⟨_, rfl⟩
  have hg : good x0 r K m i π := hi ▸ Nat.find_spec h
  rw [hi] at hq
  unfold good at hg
  push_neg at hg
  exact (hg q hq).trans (rho_le hr _)
lemma rule_displace {r : ℝ} (hr : 0 ≤ r) {π : ℚ≥0 → E d} (h : rule x0 r K m π < K) :
    ∃ q' ≤ rule x0 r K m π, 3 * r / 8 < dist (π q') x0 := by
  unfold rule at h ⊢
  split_ifs at h ⊢ with hg
  · set i := Nat.find hg
    unfold gi at h ⊢
    split_ifs at h ⊢ with hk
    · have hmin : min K (gp (m i) (Nat.find hk)) = gp (m i) (Nat.find hk) :=
        min_eq_right (le_of_not_ge fun h' => by rw [min_eq_left h'] at h; exact lt_irrefl _ h)
      rw [hmin]
      obtain ⟨q', hq', hd⟩ := Nat.find_spec hk
      exact ⟨q', hq', lt_of_le_of_lt (by rw [← rho_zero]; exact rho_mono hr (Nat.zero_le _)) hd⟩
    · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_irrefl _)
lemma bad_osc {r : ℝ} (hr : 0 < r) {π : ℚ≥0 → E d} (h0 : dist (π 0) x0 < r / 8) {i : ℕ}
    (hb : ¬ good x0 r K m i π) :
    ∃ q1 q2 : ℚ≥0, q1 < q2 ∧ q2 ≤ K ∧ ((q2 : ℚ) - q1 ≤ 1 / ((m i : ℚ) + 1)) ∧
      r / 2 * (1 / 2) ^ (i + 3) < dist (π q2) (π q1) := by
  unfold good at hb
  push_neg at hb
  obtain ⟨q', hq', hd⟩ := hb
  have hq'K : q' ≤ K := hq'.trans (gi_le x0 r K m i π)
  set k0 := ⌈q' * ((m i : ℚ≥0) + 1)⌉₊ with hk0
  have hk0pos : k0 ≠ 0 := by
    intro h0'
    rw [hk0, Nat.ceil_eq_zero] at h0'
    have hq0 : q' = 0 := by
      have : q' * ((m i : ℚ≥0) + 1) = 0 := le_antisymm h0' (by positivity)
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by positivity)
    subst hq0
    have := rho_mono hr.le (Nat.zero_le (i + 1))
    rw [rho_zero] at this
    linarith
  set q3 := gp (m i) (k0 - 1) with hq3
  have hgp : ∀ k : ℕ, ((gp (m i) k : ℚ≥0) : ℚ) = k / ((m i : ℚ) + 1) := by
    intro k; simp [gp]
  have hq3lt : q3 < q' := by
    rw [← NNRat.coe_lt_coe, hq3, hgp, div_lt_iff₀ (by positivity)]
    have := Nat.ceil_lt_add_one (show (0:ℚ≥0) ≤ q' * ((m i : ℚ≥0) + 1) by positivity)
    rw [← hk0] at this
    have h1 : ((k0 - 1 : ℕ) : ℚ) = (k0 : ℚ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hk0pos)]; simp
    rw [h1]
    have : ((k0 : ℚ≥0) : ℚ) < ((q' * ((m i : ℚ≥0) + 1) + 1 : ℚ≥0) : ℚ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hq'le : (q' : ℚ) ≤ k0 / ((m i : ℚ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have := Nat.le_ceil (q' * ((m i : ℚ≥0) + 1))
    rw [← hk0] at this
    have : ((q' * ((m i : ℚ≥0) + 1) : ℚ≥0) : ℚ) ≤ ((k0 : ℚ≥0) : ℚ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hnc : ¬ cross x0 r i q3 π := by
    intro hc
    have hex : ∃ k, cross x0 r i (gp (m i) k) π := ⟨_, hc⟩
    have : gi x0 r K m i π ≤ q3 := by
      rw [gi_le_iff]; exact Or.inr ⟨_, le_rfl, hc⟩
    exact lt_irrefl _ (lt_of_lt_of_le hq3lt (hq'.trans this))
  have hd3 : dist (π q3) x0 ≤ rho r i := by
    by_contra hc; push_neg at hc; exact hnc ⟨q3, le_rfl, hc⟩
  refine ⟨q3, q', hq3lt, hq'K, ?_, ?_⟩
  · have h1 : ((k0 - 1 : ℕ) : ℚ) = (k0 : ℚ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hk0pos)]; simp
    rw [hq3, hgp, h1]
    have : (k0 : ℚ) / ((m i : ℚ) + 1) - ((k0 : ℚ) - 1) / ((m i : ℚ) + 1) =
        1 / ((m i : ℚ) + 1) := by field_simp; ring
    linarith
  · have := dist_triangle (π q') (π q3) x0
    have e := rho_succ_sub r i
    linarith
end
end EthierKurtz.LOC


