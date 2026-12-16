-- Prove2me | Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
-- name    : Chemotaxis_Paper1_WaveRotheStep
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:40.698827+00:00
-- url     : https://prove2.me/theorems/b1557aa0-f784-5c59-b6dd-15f2817d502a
-- title:
--   Scalar Lipschitz Bounds and Green Kernel Integrability
-- statement:
--   Define the scalar reaction and the two proposed Lipschitz constants by
--   $$
--   g_a(s)=s(1-s^a),\qquad L_a(M)=1+(a+1)M^a,\qquad P_m(M)=mM^{m-1}.
--   $$
--   For $a\ge1$ and every $s\ge0$, one has $s\,s^{a-1}=s^a$. For $a\ge1$, the reaction is differentiable at every real $s$, with derivative $1-s^a-a(s\,s^{a-1})$. If $a\ge1$ and $M\ge0$, then $L_a(M)$ is nonnegative and is a Lipschitz constant for $g_a$ on $[0,M]$. If $m\ge1$ and $M\ge0$, then $P_m(M)$ is nonnegative and is a Lipschitz constant for $s\mapsto s^m$ on $[0,M]$.
--
--   The auxiliary kernel identities concern the nonnegative Green kernel $K_{c,\lambda}$ on $\mathbb R$ for $c\in\mathbb R$ and $\lambda>0$. With characteristic roots $r_+$ and $r_-$ and root separation $\Delta$, they give
--   $$
--   r_+-r_-=\Delta,\qquad \int_{(-\infty,0]}K_{c,\lambda}=\frac{1}{\Delta r_+},\qquad \int_{(0,\infty)}K_{c,\lambda}=-\frac{1}{\Delta r_-},\qquad \int_{\mathbb R}K_{c,\lambda}=\int_{\mathbb R}|K_{c,\lambda}|=\frac{1}{\lambda}.
--   $$
--   The absolute value of the piecewise kernel derivative is $\Delta^{-1}r_+e^{r_+z}$ for $z\le0$ and $\Delta^{-1}(-r_-)e^{r_-z}$ for $z>0$. It is integrable on each of these half-lines and on $\mathbb R$.
--
--   The scalar estimates control the reaction and power increments on the admissible interval. The kernel facts give the exact convolution mass and the integrability needed for convolution with the differentiated kernel.
-- source:
--   Chemotaxis/Paper1/WaveRotheStep.lean, lines 67-329, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d3.hex_d5.Def_Chemotaxis_Paper1_WaveAuxMap
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
/-- The reaction nonlinearity `g(s) = s·(1 − s^a)` as a function of the scalar
`s` (cf. `auxReaction p u y = reactionFun p.α (u y)`). -/
def reactionFun (a s : ℝ) : ℝ := s * (1 - s ^ a)
/-- Explicit Lipschitz constant of `reactionFun a` on `[0,M]`. -/
def reactionLip (a M : ℝ) : ℝ := 1 + (a + 1) * M ^ a
/-- For `s ≥ 0` and `a ≥ 1` (so that `1 + (a-1) = a` with `s^{a}` well-behaved
at `0`): `s · s^{a-1} = s^a`. -/
theorem mul_rpow_sub_one (a : ℝ) (ha : 1 ≤ a) {s : ℝ} (hs : 0 ≤ s) :
    s * s ^ (a - 1) = s ^ a := by
  have h : s ^ (1 + (a - 1)) = s * s ^ (a - 1) :=
    Real.rpow_one_add' hs (by linarith)
  have he : (1 : ℝ) + (a - 1) = a := by ring
  rw [he] at h
  exact h.symm
/-- Pointwise derivative of `reactionFun a` everywhere (using the `1 ≤ a`
branch of `rpow` differentiability). -/
theorem reactionFun_hasDerivAt (a : ℝ) (ha : 1 ≤ a) (s : ℝ) :
    HasDerivAt (reactionFun a) (1 - s ^ a - a * (s * s ^ (a - 1))) s := by
  have hp : HasDerivAt (fun r : ℝ => r ^ a) (a * s ^ (a - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inr ha)
  have hinner : HasDerivAt (fun r : ℝ => 1 - r ^ a) (-(a * s ^ (a - 1))) s := by
    have hsimpa := (hasDerivAt_const s (1 : ℝ)).sub hp
    simp only [zero_sub] at hsimpa ⊢; exact hsimpa
  have hprod : HasDerivAt (fun r : ℝ => r * (1 - r ^ a))
      (1 * (1 - s ^ a) + s * (-(a * s ^ (a - 1)))) s :=
    (hasDerivAt_id s).mul hinner
  have : (1 * (1 - s ^ a) + s * (-(a * s ^ (a - 1))))
      = 1 - s ^ a - a * (s * s ^ (a - 1)) := by ring
  rw [this] at hprod
  exact hprod
/-- `deriv (reactionFun a) s = 1 - s^a - a·(s·s^{a-1})`. -/
theorem reactionFun_deriv (a : ℝ) (ha : 1 ≤ a) (s : ℝ) :
    deriv (reactionFun a) s = 1 - s ^ a - a * (s * s ^ (a - 1)) :=
  (reactionFun_hasDerivAt a ha s).deriv
theorem reactionLip_nonneg {a M : ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M) :
    0 ≤ reactionLip a M := by
  unfold reactionLip
  have : 0 ≤ (a + 1) * M ^ a := by positivity
  linarith
/-- The reaction nonlinearity `s ↦ s(1 − s^a)` is Lipschitz on `[0,M]` with the
explicit constant `reactionLip a M = 1 + (a+1)·M^a`. -/
theorem reaction_lipschitz_on_Icc {a M : ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M) :
    LipschitzOnWith (Real.toNNReal (reactionLip a M)) (reactionFun a)
      (Set.Icc 0 M) := by
  have hconv : Convex ℝ (Set.Icc (0:ℝ) M) := convex_Icc 0 M
  apply hconv.lipschitzOnWith_of_nnnorm_deriv_le
    (fun s _ => (reactionFun_hasDerivAt a ha s).differentiableAt)
  intro s hs
  rw [Set.mem_Icc] at hs
  obtain ⟨hs0, hsM⟩ := hs
  -- |deriv| ≤ reactionLip a M
  have hsa_eq : s * s ^ (a - 1) = s ^ a := mul_rpow_sub_one a ha hs0
  have hderiv : deriv (reactionFun a) s = 1 - (a + 1) * s ^ a := by
    rw [reactionFun_deriv a ha s, hsa_eq]; ring
  -- bounds on s^a
  have hsa_nonneg : 0 ≤ s ^ a := Real.rpow_nonneg hs0 a
  have hsa_le : s ^ a ≤ M ^ a := Real.rpow_le_rpow hs0 hsM (by linarith)
  have hcoef_nonneg : 0 ≤ a + 1 := by linarith
  have habs : |deriv (reactionFun a) s| ≤ reactionLip a M := by
    rw [hderiv]
    unfold reactionLip
    rw [abs_le]
    constructor
    · have : (a + 1) * s ^ a ≤ (a + 1) * M ^ a :=
        mul_le_mul_of_nonneg_left hsa_le hcoef_nonneg
      nlinarith [hsa_nonneg]
    · nlinarith [mul_nonneg hcoef_nonneg hsa_nonneg]
  -- convert |·| ≤ r (r ≥ 0) to ‖·‖₊ ≤ toNNReal r
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (reactionLip_nonneg ha hM)]
  exact habs
/-- Explicit Lipschitz constant of `s ↦ s^m` on `[0,M]`. -/
def rpowLip (m M : ℝ) : ℝ := m * M ^ (m - 1)
theorem rpowLip_nonneg {m M : ℝ} (hm : 1 ≤ m) (hM : 0 ≤ M) :
    0 ≤ rpowLip m M := by
  unfold rpowLip; positivity
/-- The power nonlinearity `s ↦ s^m` is Lipschitz on `[0,M]` with the explicit
constant `rpowLip m M = m·M^{m-1}`. -/
theorem rpow_m_lipschitz_on_Icc {m M : ℝ} (hm : 1 ≤ m) (hM : 0 ≤ M) :
    LipschitzOnWith (Real.toNNReal (rpowLip m M)) (fun s => s ^ m)
      (Set.Icc 0 M) := by
  have hconv : Convex ℝ (Set.Icc (0:ℝ) M) := convex_Icc 0 M
  apply hconv.lipschitzOnWith_of_nnnorm_deriv_le
    (fun s _ => (Real.hasDerivAt_rpow_const (x := s) (p := m) (Or.inr hm)).differentiableAt)
  intro s hs
  rw [Set.mem_Icc] at hs
  obtain ⟨hs0, hsM⟩ := hs
  have hderiv : deriv (fun s => s ^ m) s = m * s ^ (m - 1) :=
    (Real.hasDerivAt_rpow_const (x := s) (p := m) (Or.inr hm)).deriv
  have hsm_nonneg : 0 ≤ s ^ (m - 1) := Real.rpow_nonneg hs0 (m - 1)
  have hsm_le : s ^ (m - 1) ≤ M ^ (m - 1) :=
    Real.rpow_le_rpow hs0 hsM (by linarith)
  have habs : |deriv (fun s => s ^ m) s| ≤ rpowLip m M := by
    rw [hderiv]
    unfold rpowLip
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hsm_le (by linarith)
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (rpowLip_nonneg hm hM)]
  exact habs
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
theorem greenRoots_sub (hlam : 0 < lam) :
    greenRootPlus c lam - greenRootMinus c lam = greenDelta c lam := by
  have _ := hlam
  unfold greenRootPlus greenRootMinus; ring
/-- `∫_{Iic 0} Kλ = (1/δ)/r₊`. -/
theorem greenKernel_setIntegral_Iic (hlam : 0 < lam) :
    ∫ z in Set.Iic (0:ℝ), greenKernel c lam z
      = (greenDelta c lam)⁻¹ / greenRootPlus c lam := by
  have hr := greenRootPlus_pos (c := c) hlam
  have hcongr : ∫ z in Set.Iic (0:ℝ), greenKernel c lam z
      = ∫ z in Set.Iic (0:ℝ),
          (greenDelta c lam)⁻¹ * Real.exp (greenRootPlus c lam * z) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Iic
    intro z hz
    rw [Set.mem_Iic] at hz
    simp only [greenKernel, if_pos hz]
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_exp_mul_Iic hr 0]
  simp [div_eq_mul_inv]
/-- `∫_{Ioi 0} Kλ = -(1/δ)/r₋`. -/
theorem greenKernel_setIntegral_Ioi (hlam : 0 < lam) :
    ∫ z in Set.Ioi (0:ℝ), greenKernel c lam z
      = -((greenDelta c lam)⁻¹ / greenRootMinus c lam) := by
  have hr := greenRootMinus_neg (c := c) hlam
  have hcongr : ∫ z in Set.Ioi (0:ℝ), greenKernel c lam z
      = ∫ z in Set.Ioi (0:ℝ),
          (greenDelta c lam)⁻¹ * Real.exp (greenRootMinus c lam * z) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    rw [Set.mem_Ioi] at hz
    simp only [greenKernel, if_neg (not_le.mpr hz)]
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi hr 0]
  simp [div_eq_mul_inv]
/-- **Brick 3 (exact).** `∫ Kλ = 1/λ`. -/
theorem greenKernel_integral_eq (hlam : 0 < lam) :
    ∫ z, greenKernel c lam z = lam⁻¹ := by
  have hIic := greenKernel_integrableOn_Iic (c := c) hlam
  have hIoi := greenKernel_integrableOn_Ioi (c := c) hlam
  have hfi := greenKernel_integrable (c := c) hlam
  have hsplit := MeasureTheory.integral_add_compl
    (s := Set.Iic (0:ℝ)) measurableSet_Iic hfi
  simp only [Set.compl_Iic] at hsplit
  rw [← hsplit, greenKernel_setIntegral_Iic hlam,
    greenKernel_setIntegral_Ioi hlam]
  -- (1/δ)/r₊ - (1/δ)/r₋ = (1/δ)(r₋ - r₊)/(r₊ r₋) ... = 1/λ
  have hδ := greenDelta_pos (c := c) hlam
  have hrp := greenRootPlus_pos (c := c) hlam
  have hrm := greenRootMinus_neg (c := c) hlam
  have hmul := greenRoots_mul (c := c) hlam
  have hsub := greenRoots_sub (c := c) hlam
  have hδne : greenDelta c lam ≠ 0 := ne_of_gt hδ
  have hrpne : greenRootPlus c lam ≠ 0 := ne_of_gt hrp
  have hrmne : greenRootMinus c lam ≠ 0 := ne_of_lt hrm
  have hlamne : lam ≠ 0 := ne_of_gt hlam
  field_simp
  -- goal becomes a polynomial identity in roots/δ/λ
  nlinarith [hmul, hsub, hδ, hrp, hrm,
    mul_pos hrp (neg_pos.mpr hrm)]
/-- `∫|Kλ| = ∫Kλ` since `Kλ ≥ 0`. -/
theorem greenKernel_l1_eq (hlam : 0 < lam) :
    ∫ z, |greenKernel c lam z| = lam⁻¹ := by
  have : (fun z => |greenKernel c lam z|) = greenKernel c lam := by
    funext z; exact abs_of_nonneg (greenKernel_nonneg hlam z)
  rw [this, greenKernel_integral_eq hlam]
/-- `|Kλ'|` on `Iic 0` equals `(1/δ)·r₊·e^{r₊ z}`. -/
theorem absDeriv_eqOn_Iic (hlam : 0 < lam) :
    Set.EqOn (fun z => |greenKernelDeriv c lam z|)
      (fun z => (greenDelta c lam)⁻¹ * greenRootPlus c lam
        * Real.exp (greenRootPlus c lam * z)) (Set.Iic 0) := by
  intro z hz
  rw [Set.mem_Iic] at hz
  have hδ : 0 < (greenDelta c lam)⁻¹ := inv_pos.mpr (greenDelta_pos (c := c) hlam)
  have hrp := greenRootPlus_pos (c := c) hlam
  simp only [greenKernelDeriv, if_pos hz]
  rw [abs_of_nonneg (by positivity)]
/-- `|Kλ'|` on `Ioi 0` equals `(1/δ)·(−r₋)·e^{r₋ z}`. -/
theorem absDeriv_eqOn_Ioi (hlam : 0 < lam) :
    Set.EqOn (fun z => |greenKernelDeriv c lam z|)
      (fun z => (greenDelta c lam)⁻¹ * (-greenRootMinus c lam)
        * Real.exp (greenRootMinus c lam * z)) (Set.Ioi 0) := by
  intro z hz
  rw [Set.mem_Ioi] at hz
  have hδ : 0 < (greenDelta c lam)⁻¹ := inv_pos.mpr (greenDelta_pos (c := c) hlam)
  have hrm := greenRootMinus_neg (c := c) hlam
  simp only [greenKernelDeriv, if_neg (not_le.mpr hz)]
  rw [abs_of_nonpos (by
    have : greenRootMinus c lam * Real.exp (greenRootMinus c lam * z) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hrm.le (Real.exp_pos _).le
    have h2 : (greenDelta c lam)⁻¹ * greenRootMinus c lam
        * Real.exp (greenRootMinus c lam * z)
        = (greenDelta c lam)⁻¹
          * (greenRootMinus c lam * Real.exp (greenRootMinus c lam * z)) := by ring
    rw [h2]
    exact mul_nonpos_of_nonneg_of_nonpos hδ.le this)]
  ring
theorem absDeriv_integrableOn_Iic (hlam : 0 < lam) :
    IntegrableOn (fun z => |greenKernelDeriv c lam z|) (Set.Iic 0) := by
  have hrp := greenRootPlus_pos (c := c) hlam
  have hbase : IntegrableOn
      (fun z => (greenDelta c lam)⁻¹ * greenRootPlus c lam
        * Real.exp (greenRootPlus c lam * z)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic (a := greenRootPlus c lam) hrp 0).const_mul _
  exact (hbase.congr_fun (absDeriv_eqOn_Iic hlam).symm measurableSet_Iic)
theorem absDeriv_integrableOn_Ioi (hlam : 0 < lam) :
    IntegrableOn (fun z => |greenKernelDeriv c lam z|) (Set.Ioi 0) := by
  have hrm := greenRootMinus_neg (c := c) hlam
  have hbase : IntegrableOn
      (fun z => (greenDelta c lam)⁻¹ * (-greenRootMinus c lam)
        * Real.exp (greenRootMinus c lam * z)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := greenRootMinus c lam) hrm 0).const_mul _
  exact (hbase.congr_fun (absDeriv_eqOn_Ioi hlam).symm measurableSet_Ioi)
/-- **Brick 4 (integrability).** `|Kλ'|` is integrable on `ℝ`. -/
theorem greenKernelDeriv_integrable (hlam : 0 < lam) :
    Integrable (fun z => |greenKernelDeriv c lam z|) := by
  have hIic := absDeriv_integrableOn_Iic (c := c) hlam
  have hIoi := absDeriv_integrableOn_Ioi (c := c) hlam
  rw [← integrableOn_univ,
    show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi,
        true_iff]; exact le_or_gt x 0]
  exact hIic.union hIoi
end Chemotaxis.Paper1
end
end


