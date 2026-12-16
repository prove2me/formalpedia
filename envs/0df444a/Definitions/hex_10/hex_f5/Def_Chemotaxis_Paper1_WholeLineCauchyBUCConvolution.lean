-- Prove2me | Definitions.hex_10.hex_f5.Def_Chemotaxis_Paper1_WholeLineCauchyBUCConvolution
-- name    : Chemotaxis_Paper1_WholeLineCauchyBUCConvolution
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:53.057087+00:00
-- url     : https://prove2.me/theorems/10f5d64e-94b7-5cb7-b8f8-12a55665bd1e
-- title:
--   Whole-line convolution on bounded uniformly continuous profiles
-- statement:
--   For any integrable kernel $K$ on $\mathbb R$ and any $g\in\mathrm{BUC}(\mathbb R)$, the convolution
--   $$(K*g)(x)=\int_{\mathbb R}K(z)g(x-z)\,dz$$
--   is uniformly continuous. For a continuous integrable kernel, convolution defines a continuous real-linear operator on $\mathrm{BUC}(\mathbb R)$ that sends zero to zero. Its Lipschitz constant is bounded by $\|K\|_{L^1}$, and $\|K*g\|_\infty\le\|K\|_{L^1}\|g\|_\infty$. For continuous integrable kernels $K$ and $L$, convolution by $K-L$ equals the pointwise difference of the two convolutions. At a fixed profile $g$, the difference is bounded in supremum norm by $\|K-L\|_{L^1}\|g\|_\infty$. For any $g,w\in\mathrm{BUC}(\mathbb R)$, the joint estimate is
--   $$\|K*g-L*w\|_\infty\le\|K\|_{L^1}\|g-w\|_\infty+\|K-L\|_{L^1}\|w\|_\infty.$$
--
--   These estimates control changes in the whole-line convolution separately in the supremum norm of the profile and the $L^1$ norm of the kernel.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyBUCConvolution.lean, lines 20-239, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_70.hex_e5.Def_Chemotaxis_Paper1_WaveRotheTrap
import Definitions.hex_71.hex_38.Def_Chemotaxis_Paper1_WholeLineCauchyBUC
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
theorem kernelConvVal_uniformContinuous
    {K : ℝ → ℝ} (hK_int : Integrable K) (g : WholeLineBUC) :
    UniformContinuous (kernelConvVal K g.1) := by
  have hA : 0 ≤ ∫ z : ℝ, |K z| := integral_nonneg fun z => abs_nonneg (K z)
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let A : ℝ := ∫ z : ℝ, |K z|
  let q : ℝ := ε / (A + 1)
  have hden : 0 < A + 1 := by dsimp [A]; linarith
  have hq : 0 < q := div_pos hε hden
  have hgUC : UniformContinuous (g.1 : ℝ → ℝ) := g.2
  rw [Metric.uniformContinuous_iff] at hgUC
  rcases hgUC q hq with ⟨δ, hδ, hg⟩
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  have hshift : ∀ z : ℝ, |g.1 (x - z) - g.1 (y - z)| < q := by
    intro z
    have harg : dist (x - z) (y - z) < δ := by
      simpa [Real.dist_eq] using hxy
    simpa [Real.dist_eq] using hg harg
  have hx_int : Integrable (fun z : ℝ => K z * g.1 (x - z)) := by
    refine hK_int.mul_bdd (c := ‖g.1‖)
      (g.1.continuous.comp (by fun_prop)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      simpa [Real.norm_eq_abs] using g.1.norm_coe_le_norm (x - z)
  have hy_int : Integrable (fun z : ℝ => K z * g.1 (y - z)) := by
    refine hK_int.mul_bdd (c := ‖g.1‖)
      (g.1.continuous.comp (by fun_prop)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      simpa [Real.norm_eq_abs] using g.1.norm_coe_le_norm (y - z)
  have hdiff_int : Integrable
      (fun z : ℝ => K z * g.1 (x - z) - K z * g.1 (y - z)) :=
    hx_int.sub hy_int
  have hmajor_int : Integrable (fun z : ℝ => |K z| * q) :=
    hK_int.abs.mul_const q
  have hmono :
      (∫ z : ℝ, |K z * g.1 (x - z) - K z * g.1 (y - z)|) ≤
        ∫ z : ℝ, |K z| * q := by
    apply integral_mono hdiff_int.abs hmajor_int
    intro z
    change |K z * g.1 (x - z) - K z * g.1 (y - z)| ≤ |K z| * q
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hshift z).le (abs_nonneg (K z))
  have hnorm :
      |∫ z : ℝ, K z * g.1 (x - z) - K z * g.1 (y - z)| ≤
        ∫ z : ℝ, |K z * g.1 (x - z) - K z * g.1 (y - z)| := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun z : ℝ =>
        K z * g.1 (x - z) - K z * g.1 (y - z))
  have hratio : A / (A + 1) < 1 := by
    exact (div_lt_one hden).2 (by dsimp [A]; linarith)
  have hAq : A * q < ε := by
    calc
      A * q = ε * (A / (A + 1)) := by
        dsimp [q]
        ring
      _ < ε * 1 := mul_lt_mul_of_pos_left hratio hε
      _ = ε := mul_one ε
  rw [Real.dist_eq, kernelConvVal_eq_shift K g.1 x,
    kernelConvVal_eq_shift K g.1 y, ← integral_sub hx_int hy_int]
  have hmajor_eq : (∫ z : ℝ, |K z| * q) = A * q := by
    rw [integral_mul_const]
  exact lt_of_le_of_lt (hnorm.trans (hmono.trans_eq hmajor_eq)) hAq
/-- Convolution by a continuous integrable kernel as an element of BUC. -/
def kernelConvBUC
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K)
    (g : WholeLineBUC) : WholeLineBUC :=
  ⟨greenConvBCF hK_cont hK_int g.1,
    kernelConvVal_uniformContinuous hK_int g⟩
@[simp] theorem kernelConvBUC_apply
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K)
    (g : WholeLineBUC) (x : ℝ) :
    (kernelConvBUC hK_cont hK_int g).1 x = kernelConvVal K g.1 x :=
  rfl
theorem kernelConvBUC_dist_le
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K)
    (g₁ g₂ : WholeLineBUC) :
    dist (kernelConvBUC hK_cont hK_int g₁)
        (kernelConvBUC hK_cont hK_int g₂) ≤
      (∫ z : ℝ, |K z|) * dist g₁ g₂ := by
  change dist
      (greenConvBCF hK_cont hK_int g₁.1)
      (greenConvBCF hK_cont hK_int g₂.1) ≤ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  have hsimpa := kernelConvVal_dist_le hK_cont hK_int g₁.1 g₂.1 x
  simp only [greenConvBCF_apply] at hsimpa ⊢; exact hsimpa
theorem kernelConvBUC_lipschitz
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K) :
    LipschitzWith (Real.toNNReal (∫ z : ℝ, |K z|))
      (kernelConvBUC hK_cont hK_int) := by
  have hA : 0 ≤ ∫ z : ℝ, |K z| := integral_nonneg fun z => abs_nonneg (K z)
  refine LipschitzWith.of_dist_le_mul ?_
  intro g₁ g₂
  rw [Real.coe_toNNReal _ hA]
  exact kernelConvBUC_dist_le hK_cont hK_int g₁ g₂
@[simp] theorem kernelConvBUC_zero
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K) :
    kernelConvBUC hK_cont hK_int 0 = 0 := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  simp [kernelConvBUC_apply, kernelConvVal]
theorem kernelConvBUC_add
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K)
    (g₁ g₂ : WholeLineBUC) :
    kernelConvBUC hK_cont hK_int (g₁ + g₂) =
      kernelConvBUC hK_cont hK_int g₁ +
        kernelConvBUC hK_cont hK_int g₂ := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  simp only [kernelConvBUC_apply, Submodule.coe_add,
    BoundedContinuousFunction.add_apply]
  unfold kernelConvVal
  change (∫ y : ℝ, K (x - y) * (g₁.1 y + g₂.1 y)) = _
  rw [show (fun y : ℝ => K (x - y) * (g₁.1 y + g₂.1 y)) =
      fun y : ℝ => K (x - y) * g₁.1 y + K (x - y) * g₂.1 y by
    funext y
    ring]
  rw [integral_add
    (kernelConv_integrand_integrable hK_cont hK_int g₁.1 x)
    (kernelConv_integrand_integrable hK_cont hK_int g₂.1 x)]
theorem kernelConvBUC_smul
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K)
    (c : ℝ) (g : WholeLineBUC) :
    kernelConvBUC hK_cont hK_int (c • g) =
      c • kernelConvBUC hK_cont hK_int g := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  simp only [kernelConvBUC_apply, Submodule.coe_smul_of_tower,
    BoundedContinuousFunction.coe_smul, smul_eq_mul]
  unfold kernelConvVal
  change (∫ y : ℝ, K (x - y) * (c * g.1 y)) = _
  rw [show (fun y : ℝ => K (x - y) * (c * g.1 y)) =
      fun y : ℝ => c * (K (x - y) * g.1 y) by
    funext y
    ring]
  rw [integral_const_mul]
def kernelConvBUCLinearMap
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K) :
    WholeLineBUC →ₗ[ℝ] WholeLineBUC where
  toFun := kernelConvBUC hK_cont hK_int
  map_add' := kernelConvBUC_add hK_cont hK_int
  map_smul' := kernelConvBUC_smul hK_cont hK_int
theorem kernelConvBUC_norm_le
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K)
    (g : WholeLineBUC) :
    ‖kernelConvBUC hK_cont hK_int g‖ ≤
      (∫ z : ℝ, |K z|) * ‖g‖ := by
  have h := kernelConvBUC_dist_le hK_cont hK_int g 0
  simpa using h
def kernelConvBUCCLM
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K) :
    WholeLineBUC →L[ℝ] WholeLineBUC where
  toLinearMap := kernelConvBUCLinearMap hK_cont hK_int
  cont := (kernelConvBUC_lipschitz hK_cont hK_int).continuous
theorem kernelConvVal_kernel_sub
    {K L : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K)
    (hL_cont : Continuous L) (hL_int : Integrable L)
    (g : WholeLineBUC) (x : ℝ) :
    kernelConvVal (fun z => K z - L z) g.1 x =
      kernelConvVal K g.1 x - kernelConvVal L g.1 x := by
  unfold kernelConvVal
  rw [← integral_sub
    (kernelConv_integrand_integrable hK_cont hK_int g.1 x)
    (kernelConv_integrand_integrable hL_cont hL_int g.1 x)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring
theorem kernelConvBUC_kernel_dist_le
    {K L : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K)
    (hL_cont : Continuous L) (hL_int : Integrable L)
    (g : WholeLineBUC) :
    dist (kernelConvBUC hK_cont hK_int g)
        (kernelConvBUC hL_cont hL_int g) ≤
      (∫ z : ℝ, |K z - L z|) * ‖g‖ := by
  change dist
      (greenConvBCF hK_cont hK_int g.1)
      (greenConvBCF hL_cont hL_int g.1) ≤ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  rw [Real.dist_eq]
  simp only [greenConvBCF_apply]
  rw [← kernelConvVal_kernel_sub hK_cont hK_int
    hL_cont hL_int g x]
  exact kernelConvVal_abs_le (hK_int.sub hL_int) g.1 x
theorem kernelConvBUC_joint_dist_le
    {K L : ℝ → ℝ} (hK_cont : Continuous K) (hK_int : Integrable K)
    (hL_cont : Continuous L) (hL_int : Integrable L)
    (g w : WholeLineBUC) :
    dist (kernelConvBUC hK_cont hK_int g)
        (kernelConvBUC hL_cont hL_int w) ≤
      (∫ z : ℝ, |K z|) * dist g w +
        (∫ z : ℝ, |K z - L z|) * ‖w‖ := by
  calc
    dist (kernelConvBUC hK_cont hK_int g)
        (kernelConvBUC hL_cont hL_int w) ≤
      dist (kernelConvBUC hK_cont hK_int g)
          (kernelConvBUC hK_cont hK_int w) +
        dist (kernelConvBUC hK_cont hK_int w)
          (kernelConvBUC hL_cont hL_int w) := dist_triangle _ _ _
    _ ≤ (∫ z : ℝ, |K z|) * dist g w +
        (∫ z : ℝ, |K z - L z|) * ‖w‖ :=
      add_le_add (kernelConvBUC_dist_le hK_cont hK_int g w)
        (kernelConvBUC_kernel_dist_le hK_cont hK_int hL_cont hL_int w)
end Chemotaxis.Paper1
end
end


