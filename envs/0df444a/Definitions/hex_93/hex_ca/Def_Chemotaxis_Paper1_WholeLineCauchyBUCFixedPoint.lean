-- Prove2me | Definitions.hex_93.hex_ca.Def_Chemotaxis_Paper1_WholeLineCauchyBUCFixedPoint
-- name    : Chemotaxis_Paper1_WholeLineCauchyBUCFixedPoint
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:57:49.731247+00:00
-- url     : https://prove2.me/theorems/93ca7731-0a2f-5b4a-90e3-61a176a197c6
-- title:
--   Truncated mild map and short-time fixed point on the whole line
-- statement:
--   For $M,T\ge 0$ and $u_0\in\mathrm{BUC}(\mathbb R)$, the homogeneous modified heat trajectory $t\mapsto S_tu_0$ is continuous on $[0,T]$. The globally truncated mild map acts on continuous $\mathrm{BUC}(\mathbb R)$-valued trajectories there. Its definition and the two nonnegative quantities controlling its Lipschitz constant and displacement are
--   $$
--   \begin{aligned}
--   (\mathcal M U)(t)&=S_tu_0-\chi D_F[U](t)+D_R[U](t),\\
--   q(M,T)&=|\chi|\frac{2}{\sqrt{4\pi}}L_F(M)\,2\sqrt T+(1+L_\alpha(M))T,\\
--   b(M,T)&=|\chi|\frac{2}{\sqrt{4\pi}}M^mM^\gamma\,2\sqrt T+\bigl[M+M(1+M^\alpha)\bigr]T.
--   \end{aligned}
--   $$
--   Here $L_F(M)$ is the truncated flux Lipschitz coefficient and $L_\alpha(M)$ is the reaction Lipschitz coefficient before the linear correction. For every trajectory $U$ and every $t\in[0,T]$, the distance from $(\mathcal M U)(t)$ to $S_tu_0$ is at most $b(M,T)$. For every pair $U,W$, the distance between their images at any such time is at most $q(M,T)$ times their trajectory supremum distance. The same bound holds in the trajectory supremum distance, so the map is a contraction when $q(M,T)<1$. Under that strict inequality, the collection defines a fixed point $U_*$ satisfying $U_*=\mathcal M U_*$ and $U_*(0)=u_0$. For every $t\in[0,T]$ and $x\in\mathbb R$, its pointwise mild equation is
--   $$
--   U_*(t)(x)=(S_tu_0)(x)-\chi\int_0^t I_F(t,s)(x)\,ds+\int_0^t I_R(t,s)(x)\,ds,
--   $$
--   where the integrands are those of $U_*$. The fixed point also satisfies the displacement bound $b(M,T)$ at every time in $[0,T]$. For every $M\ge 0$ and $\eta>0$, there exists $T>0$ with $q(M,T)<1$ and $b(M,T)<\eta$. For each $u_0$, taking $M=\|u_0\|_\infty+1$ gives a positive time with $q(M,T)<1$ on which the fixed point stays below the clamp ceiling for every $t\in[0,T]$ and $x\in\mathbb R$.
--
--   This collection constructs a short-time solution of the truncated mild equation and controls its distance from the homogeneous heat trajectory. The ceiling estimate addresses only the upper side of the clamp and does not assert nonnegativity.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyBUCFixedPoint.lean, lines 24-436, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_45.hex_08.Def_Chemotaxis_Paper1_WholeLineCauchyBUCDuhamelContinuity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
set_option maxSynthPendingDepth 10
theorem wholeLineCauchyHomogeneousBUC_continuous
    {T : ℝ} (hT : 0 ≤ T) (u₀ : WholeLineBUC) :
    Continuous
      (fun z : Set.Icc (0 : ℝ) T =>
        wholeLineCauchyHeatBUCTotal z.1 u₀) := by
  have _ := hT
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.1 = 0
  · exact (wholeLineCauchyHeatBUCTotal_continuousAt_zero u₀).comp_of_eq
      continuousAt_subtype_val hz
  · have hzpos : 0 < z.1 := lt_of_le_of_ne z.2.1 (Ne.symm hz)
    exact (wholeLineCauchyHeatBUCTotal_continuousAt_of_pos hzpos u₀).comp'
      continuousAt_subtype_val
/-- The globally truncated mild map on continuous BUC trajectories. -/
def wholeLineCauchyBUCMildMap
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (U : WholeLineBUCTrajectory T) :
    WholeLineBUCTrajectory T :=
  ⟨fun z =>
      wholeLineCauchyHeatBUCTotal z.1 u₀ +
        (-p.χ) • wholeLineCauchyGradientDuhamelBUC p hM hT U z.1 +
        wholeLineCauchyValueDuhamelBUC p hM hT U z.1,
    (wholeLineCauchyHomogeneousBUC_continuous hT u₀).add
      ((wholeLineCauchyGradientDuhamelBUC_continuous p hM hT U).const_smul (-p.χ)) |>.add
      (wholeLineCauchyValueDuhamelBUC_continuous p hM hT U)⟩
@[simp] theorem wholeLineCauchyBUCMildMap_apply
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (U : WholeLineBUCTrajectory T)
    (z : Set.Icc (0 : ℝ) T) :
    wholeLineCauchyBUCMildMap p hM hT u₀ U z =
      wholeLineCauchyHeatBUCTotal z.1 u₀ +
        (-p.χ) • wholeLineCauchyGradientDuhamelBUC p hM hT U z.1 +
        wholeLineCauchyValueDuhamelBUC p hM hT U z.1 :=
  rfl
/-- Sup-distance contraction coefficient of the truncated mild map. -/
def wholeLineCauchyBUCMildRate
    (p : CMParams) (M T : ℝ) : ℝ :=
  |p.χ| *
      (((2 / Real.sqrt (4 * Real.pi)) * wholeLineCauchyFluxLip p M) *
        (2 * Real.sqrt T)) +
    (1 + reactionLip p.α M) * T
/-- Uniform size of the two truncated nonlinear histories on `[0,T]`. -/
def wholeLineCauchyBUCMildDisplacement
    (p : CMParams) (M T : ℝ) : ℝ :=
  |p.χ| *
      (((2 / Real.sqrt (4 * Real.pi)) * (M ^ p.m * M ^ p.γ)) *
        (2 * Real.sqrt T)) +
    (M + M * (1 + M ^ p.α)) * T
theorem wholeLineCauchyBUCMildRate_nonneg
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    0 ≤ wholeLineCauchyBUCMildRate p M T := by
  unfold wholeLineCauchyBUCMildRate
  have hflux := wholeLineCauchyFluxLip_nonneg p hM
  have hreact := reactionLip_nonneg p.hα hM
  positivity
theorem wholeLineCauchyBUCMildDisplacement_nonneg
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    0 ≤ wholeLineCauchyBUCMildDisplacement p M T := by
  unfold wholeLineCauchyBUCMildDisplacement
  positivity
theorem wholeLineCauchyBUCMildMap_apply_dist_homogeneous_le
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (U : WholeLineBUCTrajectory T)
    (z : Set.Icc (0 : ℝ) T) :
    dist (wholeLineCauchyBUCMildMap p hM hT u₀ U z)
        (wholeLineCauchyHeatBUCTotal z.1 u₀) ≤
      wholeLineCauchyBUCMildDisplacement p M T := by
  let H := wholeLineCauchyHeatBUCTotal z.1 u₀
  let G := wholeLineCauchyGradientDuhamelBUC p hM hT U z.1
  let V := wholeLineCauchyValueDuhamelBUC p hM hT U z.1
  have hG : ‖G‖ ≤
      ((2 / Real.sqrt (4 * Real.pi)) * (M ^ p.m * M ^ p.γ)) *
        (2 * Real.sqrt T) := by
    exact (wholeLineCauchyGradientDuhamelBUC_norm_le
      p hM hT U z.2.1).trans (by
        have hbase : 0 ≤ (2 / Real.sqrt (4 * Real.pi)) *
            (M ^ p.m * M ^ p.γ) := by positivity
        apply mul_le_mul_of_nonneg_left _ hbase
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt z.2.2) (by norm_num))
  have hV : ‖V‖ ≤ (M + M * (1 + M ^ p.α)) * T :=
    (wholeLineCauchyValueDuhamelBUC_norm_le
      p hM hT U z.2.1).trans
        (mul_le_mul_of_nonneg_left z.2.2 (by positivity))
  change dist (H + (-p.χ) • G + V) H ≤ _
  rw [WholeLineBUC.dist_eq_norm_sub]
  calc
    ‖(H + (-p.χ) • G + V) - H‖ = ‖(-p.χ) • G + V‖ := by
      congr 1
      abel
    _ ≤ ‖(-p.χ) • G‖ + ‖V‖ := norm_add_le _ _
    _ = ‖-p.χ‖ * ‖G‖ + ‖V‖ := by rw [norm_smul]
    _ ≤ |p.χ| *
          (((2 / Real.sqrt (4 * Real.pi)) * (M ^ p.m * M ^ p.γ)) *
            (2 * Real.sqrt T)) +
        (M + M * (1 + M ^ p.α)) * T := by
      rw [Real.norm_eq_abs, abs_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left hG (abs_nonneg _)) hV
    _ = wholeLineCauchyBUCMildDisplacement p M T := rfl
theorem wholeLineCauchyBUCMildMap_apply_dist_le
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (U W : WholeLineBUCTrajectory T)
    (z : Set.Icc (0 : ℝ) T) :
    dist (wholeLineCauchyBUCMildMap p hM hT u₀ U z)
        (wholeLineCauchyBUCMildMap p hM hT u₀ W z) ≤
      wholeLineCauchyBUCMildRate p M T * dist U W := by
  let H := wholeLineCauchyHeatBUCTotal z.1 u₀
  let GU := wholeLineCauchyGradientDuhamelBUC p hM hT U z.1
  let GW := wholeLineCauchyGradientDuhamelBUC p hM hT W z.1
  let VU := wholeLineCauchyValueDuhamelBUC p hM hT U z.1
  let VW := wholeLineCauchyValueDuhamelBUC p hM hT W z.1
  have hbase : 0 ≤
      (2 / Real.sqrt (4 * Real.pi)) * wholeLineCauchyFluxLip p M := by
    have := wholeLineCauchyFluxLip_nonneg p hM
    positivity
  have hgradT :
      dist GU GW ≤
        (((2 / Real.sqrt (4 * Real.pi)) * wholeLineCauchyFluxLip p M) *
          (2 * Real.sqrt T)) * dist U W := by
    have hsqrt : Real.sqrt z.1 ≤ Real.sqrt T :=
      Real.sqrt_le_sqrt z.2.2
    calc
      dist GU GW ≤
          ((2 / Real.sqrt (4 * Real.pi)) *
              (wholeLineCauchyFluxLip p M * dist U W)) *
            (2 * Real.sqrt z.1) :=
        wholeLineCauchyGradientDuhamelBUC_dist_le
          p hM hT U W z.2.1
      _ = (((2 / Real.sqrt (4 * Real.pi)) *
              wholeLineCauchyFluxLip p M) *
            (2 * Real.sqrt z.1)) * dist U W := by ring
      _ ≤ (((2 / Real.sqrt (4 * Real.pi)) *
              wholeLineCauchyFluxLip p M) *
            (2 * Real.sqrt T)) * dist U W := by
        apply mul_le_mul_of_nonneg_right _ dist_nonneg
        apply mul_le_mul_of_nonneg_left _ hbase
        exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
  have hvalueT :
      dist VU VW ≤ ((1 + reactionLip p.α M) * T) * dist U W := by
    have hreact : 0 ≤ 1 + reactionLip p.α M := by
      linarith [reactionLip_nonneg p.hα hM]
    calc
      dist VU VW ≤
          ((1 + reactionLip p.α M) * dist U W) * z.1 :=
        wholeLineCauchyValueDuhamelBUC_dist_le
          p hM hT U W z.2.1
      _ = ((1 + reactionLip p.α M) * z.1) * dist U W := by ring
      _ ≤ ((1 + reactionLip p.α M) * T) * dist U W := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left z.2.2 hreact) dist_nonneg
  have hchem : dist ((-p.χ) • GU) ((-p.χ) • GW) ≤
      |p.χ| * ((((2 / Real.sqrt (4 * Real.pi)) *
        wholeLineCauchyFluxLip p M) * (2 * Real.sqrt T)) * dist U W) := by
    calc
      dist ((-p.χ) • GU) ((-p.χ) • GW) ≤
          ‖-p.χ‖ * dist GU GW := dist_smul_le _ _ _
      _ ≤ |p.χ| * ((((2 / Real.sqrt (4 * Real.pi)) *
          wholeLineCauchyFluxLip p M) * (2 * Real.sqrt T)) * dist U W) := by
        rw [Real.norm_eq_abs, abs_neg]
        exact mul_le_mul_of_nonneg_left hgradT (abs_nonneg _)
  change dist (H + (-p.χ) • GU + VU) (H + (-p.χ) • GW + VW) ≤ _
  calc
    dist (H + (-p.χ) • GU + VU) (H + (-p.χ) • GW + VW) ≤
        dist (H + (-p.χ) • GU) (H + (-p.χ) • GW) + dist VU VW :=
      dist_add_add_le _ _ _ _
    _ ≤ (dist H H + dist ((-p.χ) • GU) ((-p.χ) • GW)) + dist VU VW := by
      gcongr
      exact dist_add_add_le _ _ _ _
    _ ≤ |p.χ| * ((((2 / Real.sqrt (4 * Real.pi)) *
          wholeLineCauchyFluxLip p M) * (2 * Real.sqrt T)) * dist U W) +
        ((1 + reactionLip p.α M) * T) * dist U W := by
      rw [dist_self, zero_add]
      exact add_le_add hchem hvalueT
    _ = wholeLineCauchyBUCMildRate p M T * dist U W := by
      unfold wholeLineCauchyBUCMildRate
      ring
theorem wholeLineCauchyBUCMildMap_dist_le
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (U W : WholeLineBUCTrajectory T) :
    dist (wholeLineCauchyBUCMildMap p hM hT u₀ U)
        (wholeLineCauchyBUCMildMap p hM hT u₀ W) ≤
      wholeLineCauchyBUCMildRate p M T * dist U W := by
  refine (ContinuousMap.dist_le
    (mul_nonneg (wholeLineCauchyBUCMildRate_nonneg p hM hT) dist_nonneg)).2 ?_
  intro z
  exact wholeLineCauchyBUCMildMap_apply_dist_le p hM hT u₀ U W z
theorem wholeLineCauchyBUCMildMap_lipschitz
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) :
    LipschitzWith
      (NNReal.mk (wholeLineCauchyBUCMildRate p M T)
        (wholeLineCauchyBUCMildRate_nonneg p hM hT))
      (wholeLineCauchyBUCMildMap p hM hT u₀) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro U W
  exact wholeLineCauchyBUCMildMap_dist_le p hM hT u₀ U W
theorem wholeLineCauchyBUCMildMap_contracting
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (hsmall : wholeLineCauchyBUCMildRate p M T < 1) :
    ContractingWith
      (NNReal.mk (wholeLineCauchyBUCMildRate p M T)
        (wholeLineCauchyBUCMildRate_nonneg p hM hT))
      (wholeLineCauchyBUCMildMap p hM hT u₀) :=
  ⟨by
    rw [← NNReal.coe_lt_coe]
    exact hsmall,
    wholeLineCauchyBUCMildMap_lipschitz p hM hT u₀⟩
/-- The Banach fixed point of the globally truncated mild map. -/
def wholeLineCauchyBUCMildFixedPoint
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (hsmall : wholeLineCauchyBUCMildRate p M T < 1) :
    WholeLineBUCTrajectory T :=
  ContractingWith.fixedPoint
    (wholeLineCauchyBUCMildMap p hM hT u₀)
    (wholeLineCauchyBUCMildMap_contracting p hM hT u₀ hsmall)
theorem wholeLineCauchyBUCMildFixedPoint_isFixedPt
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (hsmall : wholeLineCauchyBUCMildRate p M T < 1) :
    IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀)
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) :=
  (wholeLineCauchyBUCMildMap_contracting
    p hM hT u₀ hsmall).fixedPoint_isFixedPt
theorem wholeLineCauchyBUCMildFixedPoint_eq_mildMap
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (hsmall : wholeLineCauchyBUCMildRate p M T < 1) :
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall =
      wholeLineCauchyBUCMildMap p hM hT u₀
        (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) :=
  (wholeLineCauchyBUCMildFixedPoint_isFixedPt
    p hM hT u₀ hsmall).symm
/-- Pointwise mild equation for the canonical BUC fixed point. -/
theorem wholeLineCauchyBUCMildFixedPoint_apply_eq
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (z : Set.Icc (0 : ℝ) T) (x : ℝ) :
    (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x =
      (wholeLineCauchyHeatBUCTotal z.1 u₀).1 x +
        (-p.χ) *
          (wholeLineCauchyGradientDuhamelBUC p hM hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) z.1).1 x +
        (wholeLineCauchyValueDuhamelBUC p hM hT
          (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) z.1).1 x := by
  have hfix := congrArg
    (fun U : WholeLineBUCTrajectory T => (U z).1 x)
    (wholeLineCauchyBUCMildFixedPoint_eq_mildMap
      p hM hT u₀ hsmall)
  simpa [wholeLineCauchyBUCMildMap, smul_eq_mul] using hfix
/-- Pointwise mild equation with both BUC-valued Bochner histories evaluated
as scalar interval integrals. -/
theorem wholeLineCauchyBUCMildFixedPoint_apply_eq_integrals
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (z : Set.Icc (0 : ℝ) T) (x : ℝ) :
    (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x =
      (wholeLineCauchyHeatBUCTotal z.1 u₀).1 x +
        (-p.χ) * (∫ s in (0 : ℝ)..z.1,
          (wholeLineCauchyGradientBUCIntegrand p hM hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall)
            z.1 s).1 x) +
        (∫ s in (0 : ℝ)..z.1,
          (wholeLineCauchyValueBUCIntegrand p hM hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall)
            z.1 s).1 x) := by
  rw [wholeLineCauchyBUCMildFixedPoint_apply_eq]
  rw [wholeLineCauchyGradientDuhamelBUC_apply p hM hT _ z.2.1 x]
  rw [wholeLineCauchyValueDuhamelBUC_apply p hM hT _ z.2.1 x]
theorem wholeLineCauchyBUCMildFixedPoint_initial
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩) :
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall ⟨0, hzero⟩ = u₀ := by
  have hfix := congrArg
    (fun U : WholeLineBUCTrajectory T => U ⟨0, hzero⟩)
    (wholeLineCauchyBUCMildFixedPoint_eq_mildMap
      p hM hT u₀ hsmall)
  simpa [wholeLineCauchyBUCMildMap,
    wholeLineCauchyHeatBUCTotal,
    wholeLineCauchyGradientDuhamelBUC,
    wholeLineCauchyValueDuhamelBUC] using hfix
theorem wholeLineCauchyBUCMildFixedPoint_dist_homogeneous_le
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (z : Set.Icc (0 : ℝ) T) :
    dist (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z)
        (wholeLineCauchyHeatBUCTotal z.1 u₀) ≤
      wholeLineCauchyBUCMildDisplacement p M T := by
  rw [wholeLineCauchyBUCMildFixedPoint_eq_mildMap]
  exact wholeLineCauchyBUCMildMap_apply_dist_homogeneous_le
    p hM hT u₀ _ z
theorem exists_pos_time_wholeLineCauchyBUCRate_and_displacement
    (p : CMParams) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ T : ℝ, 0 < T ∧
      wholeLineCauchyBUCMildRate p M T < 1 ∧
      wholeLineCauchyBUCMildDisplacement p M T < η := by
  have hrate_cont : ContinuousAt
      (fun T : ℝ => wholeLineCauchyBUCMildRate p M T) 0 := by
    unfold wholeLineCauchyBUCMildRate
    fun_prop
  have hdisp_cont : ContinuousAt
      (fun T : ℝ => wholeLineCauchyBUCMildDisplacement p M T) 0 := by
    unfold wholeLineCauchyBUCMildDisplacement
    fun_prop
  rw [Metric.continuousAt_iff] at hrate_cont hdisp_cont
  obtain ⟨δ₁, hδ₁, hrate_close⟩ := hrate_cont 1 (by norm_num)
  obtain ⟨δ₂, hδ₂, hdisp_close⟩ := hdisp_cont η hη
  let δ := min δ₁ δ₂
  let T := δ / 2
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hT : 0 < T := by dsimp [T]; linarith
  have hTδ₁ : dist T 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hT]
    dsimp [T, δ]
    have := min_le_left δ₁ δ₂
    linarith
  have hTδ₂ : dist T 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hT]
    dsimp [T, δ]
    have := min_le_right δ₁ δ₂
    linarith
  have hrate := hrate_close hTδ₁
  have hdisp := hdisp_close hTδ₂
  have hrate_zero : wholeLineCauchyBUCMildRate p M 0 = 0 := by
    simp [wholeLineCauchyBUCMildRate]
  have hdisp_zero : wholeLineCauchyBUCMildDisplacement p M 0 = 0 := by
    simp [wholeLineCauchyBUCMildDisplacement]
  rw [hrate_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg (wholeLineCauchyBUCMildRate_nonneg p hM hT.le)] at hrate
  rw [hdisp_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg
      (wholeLineCauchyBUCMildDisplacement_nonneg p hM hT.le)] at hdisp
  exact ⟨T, hT, hrate, hdisp⟩
/-- A canonical short-time fixed point stays below its clamp ceiling.  This is
the upper half of clamp inactivity; nonnegativity is a separate comparison
argument. -/
theorem exists_wholeLineCauchyBUCMildFixedPoint_below_clamp
    (p : CMParams) (u₀ : WholeLineBUC) :
    let M := ‖u₀‖ + 1
    ∃ (T : ℝ) (hT : 0 < T)
      (hsmall : wholeLineCauchyBUCMildRate p M T < 1),
      ∀ (z : Set.Icc (0 : ℝ) T) (x : ℝ),
        (wholeLineCauchyBUCMildFixedPoint p (by positivity) hT.le
          u₀ hsmall z).1 x < M := by
  let M := ‖u₀‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨T, hT, hsmall, hdisp⟩ :=
    exists_pos_time_wholeLineCauchyBUCRate_and_displacement
      p hM (by norm_num : (0 : ℝ) < 1)
  refine ⟨T, hT, hsmall, ?_⟩
  intro z x
  let U := wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z
  let H := wholeLineCauchyHeatBUCTotal z.1 u₀
  have hUH : dist U H ≤ wholeLineCauchyBUCMildDisplacement p M T :=
    wholeLineCauchyBUCMildFixedPoint_dist_homogeneous_le
      p hM hT.le u₀ hsmall z
  have hpoint : |U.1 x - H.1 x| ≤
      wholeLineCauchyBUCMildDisplacement p M T :=
    (WholeLineBUC.pointwise_abs_sub_le_dist U H x).trans hUH
  have hHnorm : ‖H‖ ≤ ‖u₀‖ :=
    wholeLineCauchyHeatBUCTotal_norm_le_of_nonneg z.2.1 u₀
  calc
    U.1 x ≤ H.1 x + |U.1 x - H.1 x| := by
      linarith [le_abs_self (U.1 x - H.1 x)]
    _ ≤ ‖H‖ + wholeLineCauchyBUCMildDisplacement p M T :=
      add_le_add (WholeLineBUC.apply_le_norm H x) hpoint
    _ ≤ ‖u₀‖ + wholeLineCauchyBUCMildDisplacement p M T :=
      add_le_add hHnorm le_rfl
    _ < ‖u₀‖ + 1 := by linarith
    _ = M := rfl
end Chemotaxis.Paper1
end
end


