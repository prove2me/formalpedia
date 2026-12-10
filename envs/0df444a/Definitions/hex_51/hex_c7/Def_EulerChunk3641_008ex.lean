-- Prove2me | Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
-- name    : EulerChunk3641_008ex
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T07:03:15.848008+00:00
-- url     : https://prove2.me/theorems/51c73b4b-f8d3-5805-a164-7f5ca0ebf218
-- title:
--   Euler blowup chunk 008ex (#3641)
-- statement:
--   Chunk 008ex of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_23.hex_26.Def_EulerChunk3641_005
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.ContinuousMap.Algebra

import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_be.hex_b0.Def_EulerChunk3641_008b
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
section EulerChunkUnit

/-! Actual spatial L² paths of the constructed correction and its pressure
on every fixed continuous phase graph, including every cylinder word and
the genuine time derivative. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolev
  EulerMetricTransport EulerVolterraConvolution EulerAllOrderCorrectionData

variable (P : ℝ) [Fact (0 < P)]
  {T : ℝ} {hT : 0 < T} {A : Data P T}
  (B : Budget P hT A)
  (θ : Vector3 → AddCircle P) (hθ : Continuous θ)

def Budget.graphCorrectionWordPath (n : ℕ) (w : Fin n → Fin 4) :
    C(Icc (0 : ℝ) T,Lp Vector3 2 (volume : Measure Vector3)) :=
  (B.fieldTower P).canonicalGraphWordPath θ hθ n w

def Budget.graphTimeDerivativeWordPath (n : ℕ) (w : Fin n → Fin 4) :
    C(Icc (0 : ℝ) T,Lp Vector3 2 (volume : Measure Vector3)) :=
  (B.timeDerivativeTower P).canonicalGraphWordPath θ hθ n w

def Budget.graphPressureWordPath (n : ℕ) (w : Fin n → Fin 4) :
    C(Icc (0 : ℝ) T,Lp Vector3 2 (volume : Measure Vector3)) :=
  (B.pressureTower P).canonicalGraphWordPath θ hθ n w

theorem Budget.correctionTower_pointField (t : Icc (0 : ℝ) T) :
    (B.fieldTower P).pointField t = B.pointField P t :=
  (B.fieldTower P).pointField_unique t (B.pointField P t)
    (Continuous.uncurry_left t (B.pointField_joint_continuous P)) (B.pointField_ae P t)

theorem Budget.pressureTower_pointField (t : Icc (0 : ℝ) T) :
    (B.pressureTower P).pointField t = B.pointPressure P t :=
  (B.pressureTower P).pointField_unique t (B.pointPressure P t)
    (Continuous.uncurry_left t (B.pointPressure_joint_continuous P)) (B.pointPressure_ae P t)

theorem Budget.graphCorrectionWordPath_ae (n : ℕ) (w : Fin n → Fin 4)
    (t : Icc (0 : ℝ) T) :
    (B.graphCorrectionWordPath P θ hθ n w t : Vector3 → Vector3) =ᵐ[volume]
      fun x => iteratedFieldDerivative P w (B.pointField P t) (x,θ x) := by
  simpa only [Budget.graphCorrectionWordPath,B.correctionTower_pointField P t] using
    (B.fieldTower P).canonicalGraphWordPath_ae θ hθ n w t

theorem Budget.graphPressureWordPath_ae (n : ℕ) (w : Fin n → Fin 4)
    (t : Icc (0 : ℝ) T) :
    (B.graphPressureWordPath P θ hθ n w t : Vector3 → Vector3) =ᵐ[volume]
      fun x => iteratedFieldDerivative P w (B.pointPressure P t) (x,θ x) := by
  simpa only [Budget.graphPressureWordPath,B.pressureTower_pointField P t] using
    (B.pressureTower P).canonicalGraphWordPath_ae θ hθ n w t

theorem Budget.graphCorrectionWordPath_hasDerivAt (n : ℕ) (w : Fin n → Fin 4)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le (B.graphCorrectionWordPath P θ hθ n w))
      (B.graphTimeDerivativeWordPath P θ hθ n w ⟨t,ht.1.le,ht.2.le⟩) t :=
  (B.fieldTower P).canonicalGraphWordPath_hasDerivAt θ hθ (B.timeDerivativeTower P)
    hT.le n w (n+6) (by omega) t ht
    (B.fieldTower_hasDerivAt_timeDerivativeTower P (n+6) (by omega) t ht)

theorem Budget.graphCorrectionWordPath_initial (n : ℕ) (w : Fin n → Fin 4) :
    B.graphCorrectionWordPath P θ hθ n w ⟨0,le_rfl,hT.le⟩ = 0 := by
  have h := (B.fieldTower P).canonicalGraphWordPath_norm_sq_le θ hθ n w ⟨0,le_rfl,hT.le⟩
  rw [B.fieldTower_initial P (n+1),norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero] at h
  apply norm_eq_zero.mp
  change ‖(B.fieldTower P).canonicalGraphWordPath θ hθ n w ⟨0,le_rfl,hT.le⟩‖ = 0
  nlinarith [norm_nonneg ((B.fieldTower P).canonicalGraphWordPath θ hθ n w ⟨0,le_rfl,hT.le⟩)]

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual algebra of coherent all-order fields, including multiplication
by the genuine coefficient towers of the source deformation. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSobolevCoefficientPressure EulerMetricTransport

variable {P T : ℝ} [Fact (0 < P)] (A B : EulerAllOrderCorrectionData.FieldTower P T)

def add : EulerAllOrderCorrectionData.FieldTower P T where
  field := A.field+B.field
  realization q := A.realization q+B.realization q
  value_eq q t := by
    change value P (A.realization q t)+value P (B.realization q t)=_
    rw [A.value_eq,B.value_eq]
    rfl

def smul (c : ℝ) : EulerAllOrderCorrectionData.FieldTower P T where
  field := c • A.field
  realization q := c • A.realization q
  value_eq q t := by
    change c • value P (A.realization q t)=_
    rw [A.value_eq]
    rfl

theorem add_pointField (t : Icc (0 : ℝ) T) :
    (A.add B).pointField t = fun x => A.pointField t x+B.pointField t x := by
  apply (A.add B).pointField_unique t _
    ((Continuous.uncurry_left t A.pointField_joint_continuous).add
      (Continuous.uncurry_left t B.pointField_joint_continuous))
  filter_upwards [Lp.coeFn_add (A.field t) (B.field t),A.pointField_ae t,B.pointField_ae t]
    with x hs ha hb
  exact hs.trans (congrArg₂ (·+·) ha hb)

theorem smul_pointField (c : ℝ) (t : Icc (0 : ℝ) T) :
    (A.smul c).pointField t = fun x => c • A.pointField t x := by
  apply (A.smul c).pointField_unique t _
    ((Continuous.uncurry_left t A.pointField_joint_continuous).const_smul c)
  filter_upwards [Lp.coeFn_smul c (A.field t),A.pointField_ae t] with x hs ha
  exact hs.trans (congrArg (c • ·) ha)

def multiply (C : CoefficientTower P T) : EulerAllOrderCorrectionData.FieldTower P T where
  field := (valueOperator P 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)
    ⟨fun t => coefficientSobolevOperator P (C.jet 0 t) (A.realization 0 t),
      (C.continuous 0).clm_apply (A.realization 0).continuous⟩
  realization q := ⟨fun t => coefficientSobolevOperator P (C.jet q t) (A.realization q t),
    (C.continuous q).clm_apply (A.realization q).continuous⟩
  value_eq q t := by
    change value P (coefficientSobolevOperator P (C.jet q t) (A.realization q t))=
      value P (coefficientSobolevOperator P (C.jet 0 t) (A.realization 0 t))
    rw [coefficientSobolevOperator_value,coefficientSobolevOperator_value,A.value_eq,A.value_eq]

theorem multiply_field (C : CoefficientTower P T) (t : Icc (0 : ℝ) T) :
    (A.multiply C).field t = (C.coefficient t).operator (A.field t) := by
  change value P (coefficientSobolevOperator P (C.jet 0 t) (A.realization 0 t))=_
  rw [coefficientSobolevOperator_value,A.value_eq]

theorem multiply_pointField (C : CoefficientTower P T) (t : Icc (0 : ℝ) T) :
    (A.multiply C).pointField t =
      fun x => (C.coefficient t).coefficient x (A.pointField t x) := by
  apply (A.multiply C).pointField_unique t _
    ((smoothField_continuous P _ (C.coefficient t).smooth).clm_apply
      (Continuous.uncurry_left t A.pointField_joint_continuous))
  rw [A.multiply_field C t]
  filter_upwards [(C.coefficient t).operator_ae (A.field t),A.pointField_ae t] with x hc ha
  exact hc.trans (congrArg ((C.coefficient t).coefficient x) ha)

end EulerAllOrderCorrectionData.FieldTower
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact ordinary derivatives of the raw covering field of a smooth cylinder representative. -/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerTransportDerivatives EulerLiftedWeakDerivative
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fact (0 < P)] [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem coverField_eq_local (f : LiftDomain P → V) :
    (fun z : LiftTangent => f (z.1,(z.2 : AddCircle P))) = localFieldLift P f 0 := by
  funext z
  simp only [localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add]

omit [Fact (0 < P)] in
theorem coverField_fderiv (f : LiftDomain P → V) (z : LiftTangent) :
    fderiv ℝ (fun y : LiftTangent => f (y.1,(y.2 : AddCircle P))) z =
      fieldFDeriv P f (z.1,(z.2 : AddCircle P)) := by
  rw [coverField_eq_local]
  exact (fderiv_localFieldLift_cover P f z).symm

omit [Fact (0 < P)] in
theorem coverField_contDiff (f : LiftDomain P → V)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) :
    ContDiff ℝ ∞ (fun z : LiftTangent => f (z.1,(z.2 : AddCircle P))) := by
  rw [coverField_eq_local]
  exact hf 0

omit [Fact (0 < P)] in
/-- The raw spatial derivative is exactly the spatial restriction of the cylinder derivative. -/
theorem coverField_spatial_fderiv (f : LiftDomain P → V)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) (x : Space) (θ : ℝ) :
    fderiv ℝ (fun y : Space => f (y,(θ : AddCircle P))) x =
      (fieldFDeriv P f (x,(θ : AddCircle P))).comp (ContinuousLinearMap.inl ℝ Space ℝ) := by
  have hi : HasFDerivAt (fun y : Space => (y,θ)) (ContinuousLinearMap.inl ℝ Space ℝ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const θ x)
  have hd := ((coverField_contDiff P f hf).differentiable (by simp) (x,θ)).hasFDerivAt.comp x hi
  simpa only [Function.comp_def, coverField_fderiv] using hd.fderiv

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact finite graded identities for the literal packet residual. -/

noncomputable section

namespace EulerFiniteGrades

open Finset

variable {V W Q : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Q] [Module ℝ Q]

def evaluate (M : ℕ) (κ : ℝ) (u : ℕ → V) : V :=
  ∑ n ∈ range (M+1), κ^n • u n

def truncate (M : ℕ) (u : ℕ → V) (n : ℕ) : V := if n ≤ M then u n else 0

def convolution (M : ℕ) (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) (n : ℕ) : Q :=
  ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), if i+j=n then B (u i) (v j) else 0

theorem evaluate_add (M : ℕ) (κ : ℝ) (u v : ℕ → V) :
    evaluate M κ (fun n => u n+v n) = evaluate M κ u+evaluate M κ v := by
  simp only [evaluate, smul_add, sum_add_distrib]

theorem map_evaluate (M : ℕ) (κ : ℝ) (L : V →ₗ[ℝ] W) (u : ℕ → V) :
    L (evaluate M κ u) = evaluate M κ (fun n => L (u n)) := by
  simp only [evaluate, map_sum, map_smul]

/-- Bilinearity expands the actual finite evaluated packet into its exact grades. -/
theorem bilinear_evaluate (M : ℕ) (κ : ℝ) (B : V →ₗ[ℝ] W →ₗ[ℝ] Q)
    (u : ℕ → V) (v : ℕ → W) :
    B (evaluate M κ u) (evaluate M κ v) = evaluate (2*M) κ (convolution M B u v) := by
  calc
    _ = ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), κ^(i+j) • B (u i) (v j) := by
      simp only [evaluate, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_sum, smul_smul, pow_add]
      rw [sum_comm]
      simp only [mul_comm]
    _ = ∑ i ∈ range (M+1), ∑ j ∈ range (M+1),
        ∑ n ∈ range (2*M+1), κ^n • (if i+j=n then B (u i) (v j) else 0) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      have hmem : i+j ∈ range (2*M+1) := by
        simp only [mem_range] at hi hj ⊢
        omega
      simp only [smul_ite, smul_zero, sum_ite_eq, hmem, ite_true]
    _ = evaluate (2*M) κ (convolution M B u v) := by
      symm
      unfold evaluate convolution
      simp only [smul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]

theorem convolution_above (M n : ℕ) (hn : 2*M < n)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) :
    convolution M B u v n = 0 := by
  unfold convolution
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have hne : i+j ≠ n := by
    simp only [mem_range] at hi hj
    omega
  exact if_neg hne

theorem convolution_zero (M : ℕ) (B : V →ₗ[ℝ] W →ₗ[ℝ] Q)
    (u : ℕ → V) (v : ℕ → W) (hu : u 0 = 0) : convolution M B u v 0 = 0 := by
  unfold convolution
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases h : i+j=0
  · have hi : i=0 := by omega
    rw [if_pos h, hi, hu, map_zero, LinearMap.zero_apply]
  · exact if_neg h

/-- A vanishing constant term justifies the fast derivative's inverse power of κ. -/
theorem inverse_evaluate (M : ℕ) (κ : ℝ) (hκ : κ ≠ 0) (u : ℕ → V) (hu : u 0=0) :
    κ⁻¹ • evaluate M κ u = ∑ n ∈ range M, κ^n • u (n+1) := by
  rw [evaluate, sum_range_succ']
  simp only [pow_zero, one_smul, hu, add_zero, smul_sum, smul_smul]
  apply sum_congr rfl
  intro n _
  congr 1
  rw [pow_succ]
  field_simp [hκ]

/-- Exact cancellation of low grades leaves only the literal finite high-grade tail. -/
theorem evaluate_eq_tail (M K : ℕ) (hK : K ≤ M+1) (κ : ℝ) (u : ℕ → V)
    (hzero : ∀ n < K, u n = 0) :
    evaluate M κ u = ∑ n ∈ Ico K (M+1), κ^n • u n := by
  have hz : ∑ n ∈ range K, κ^n • u n = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [hzero n (mem_range.mp hn), smul_zero]
  have h := sum_range_add_sum_Ico (fun n => κ^n • u n) hK
  rw [hz, zero_add] at h
  exact h.symm

end EulerFiniteGrades
end
end EulerChunkUnit

section EulerChunkUnit

/-! Degree bounds and the exact shift caused by a fast derivative. -/

noncomputable section

namespace EulerFiniteGrades

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

omit [Module ℝ V] in
@[simp] theorem truncate_of_le (M n : ℕ) (u : ℕ → V) (hn : n ≤ M) :
    truncate M u n = u n := if_pos hn

omit [Module ℝ V] in
@[simp] theorem truncate_of_gt (M n : ℕ) (u : ℕ → V) (hn : M < n) :
    truncate M u n = 0 := if_neg (not_le.mpr hn)

theorem evaluate_extend (M N : ℕ) (hMN : M ≤ N) (κ : ℝ) (u : ℕ → V)
    (hu : ∀ n, M < n → u n=0) : evaluate N κ u = evaluate M κ u := by
  have hz : ∑ n ∈ Ico (M+1) (N+1), κ^n • u n = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [hu n (by have h := (mem_Ico.mp hn).1; omega), smul_zero]
  have h := sum_range_add_sum_Ico (fun n => κ^n • u n) (Nat.add_le_add_right hMN 1)
  rw [hz, add_zero] at h
  exact h.symm

theorem evaluate_truncate (M : ℕ) (κ : ℝ) (u : ℕ → V) :
    evaluate M κ (truncate M u) = evaluate M κ u := by
  apply sum_congr rfl
  intro n hn
  rw [truncate_of_le M n u (by have h := mem_range.mp hn; omega)]

theorem evaluate_truncate_extend (M N : ℕ) (hMN : M ≤ N) (κ : ℝ) (u : ℕ → V) :
    evaluate N κ (truncate M u) = evaluate M κ u :=
  (evaluate_extend M N hMN κ (truncate M u) (fun n hn => truncate_of_gt M n u hn)).trans
    (evaluate_truncate M κ u)

def shiftDown (M : ℕ) (u : ℕ → V) (n : ℕ) : V := truncate M u (n+1)

omit [Module ℝ V] in
theorem shiftDown_above (M n : ℕ) (u : ℕ → V) (hn : M ≤ n) : shiftDown M u n = 0 :=
  truncate_of_gt M (n+1) u (by omega)

theorem inverse_evaluate_shiftDown (M : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (u : ℕ → V) (hu : u 0=0) :
    κ⁻¹ • evaluate M κ u = evaluate M κ (shiftDown M u) := by
  rw [inverse_evaluate M κ hκ u hu, evaluate, sum_range_succ]
  rw [shiftDown_above M M u le_rfl, smul_zero, add_zero]
  apply sum_congr rfl
  intro n hn
  rw [shiftDown, truncate_of_le M (n+1) u (by have h := mem_range.mp hn; omega)]

theorem inverse_evaluate_shiftDown_extend (M N : ℕ) (hMN : M ≤ N)
    (κ : ℝ) (hκ : κ ≠ 0) (u : ℕ → V) (hu : u 0=0) :
    κ⁻¹ • evaluate M κ u = evaluate N κ (shiftDown M u) :=
  (inverse_evaluate_shiftDown M κ hκ u hu).trans
    (evaluate_extend M N hMN κ (shiftDown M u) (fun n hn => shiftDown_above M n u hn.le)).symm

end EulerFiniteGrades
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Exact grade expansion of a finite packet's momentum residual. The operators
may be instantiated by the actual value/derivative jets at each space-time
point; this file proves the finite algebra and does not assume an Euler solve.
-/

noncomputable section

namespace EulerPacketResidual

open Finset EulerFiniteGrades

variable {V Q W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Q] [Module ℝ Q] [AddCommGroup W] [Module ℝ W]

def residual (M : ℕ) (κ : ℝ) (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W)
    (B C : V →ₗ[ℝ] V →ₗ[ℝ] W) (u : ℕ → V) (p : ℕ → Q) : W :=
  L (evaluate M κ u) + G (evaluate M κ p) + κ⁻¹ • H (evaluate M κ p) +
    B (evaluate M κ u) (evaluate M κ u) + κ⁻¹ • C (evaluate M κ u) (evaluate M κ u)

def coefficient (M : ℕ) (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W)
    (B C : V →ₗ[ℝ] V →ₗ[ℝ] W) (u : ℕ → V) (p : ℕ → Q) (n : ℕ) : W :=
  truncate M (fun j => L (u j)) n + truncate M (fun j => G (p j)) n +
    shiftDown M (fun j => H (p j)) n + convolution M B u u n +
    shiftDown (2*M) (convolution M C u u) n

/-- The fast terms lose one grade, with their potentially negative grade proved absent. -/
theorem residual_eq_evaluate (M : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (u : ℕ → V) (p : ℕ → Q) (hu : u 0=0) (hp : H (p 0)=0) :
    residual M κ L G H B C u p = evaluate (2*M) κ (coefficient M L G H B C u p) := by
  have hL := evaluate_truncate_extend M (2*M) (by omega) κ (fun j => L (u j))
  have hG := evaluate_truncate_extend M (2*M) (by omega) κ (fun j => G (p j))
  have hH := inverse_evaluate_shiftDown_extend M (2*M) (by omega) κ hκ (fun j => H (p j)) hp
  have hC := inverse_evaluate_shiftDown (2*M) κ hκ (convolution M C u u)
    (convolution_zero M C u u hu)
  unfold residual
  rw [bilinear_evaluate M κ B u u, bilinear_evaluate M κ C u u]
  rw [map_evaluate M κ L u, map_evaluate M κ G p, map_evaluate M κ H p]
  rw [← hL, ← hG, hH, hC]
  simp only [coefficient, evaluate, smul_add, sum_add_distrib]

/-- Cancellation of each low coefficient removes precisely those grades from the actual residual. -/
theorem residual_eq_tail (M K : ℕ) (hK : K ≤ 2*M+1) (κ : ℝ) (hκ : κ ≠ 0)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (u : ℕ → V) (p : ℕ → Q) (hu : u 0=0) (hp : H (p 0)=0)
    (hcancel : ∀ n < K, coefficient M L G H B C u p n=0) :
    residual M κ L G H B C u p =
      ∑ n ∈ Ico K (2*M+1), κ^n • coefficient M L G H B C u p n := by
  rw [residual_eq_evaluate M κ hκ L G H B C u p hu hp]
  exact evaluate_eq_tail (2*M) K hK κ _ hcancel

/-- For N profiles plus the last divergence corrector, the remaining grades are N+1 through 2N+2. -/
theorem packet_residual_eq_tail (N : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (u : ℕ → V) (p : ℕ → Q) (hu : u 0=0) (hp : H (p 0)=0)
    (hcancel : ∀ n ≤ N, coefficient (N+1) L G H B C u p n=0) :
    residual (N+1) κ L G H B C u p =
      ∑ n ∈ Ico (N+1) (2*N+3), κ^n • coefficient (N+1) L G H B C u p n := by
  have h := residual_eq_tail (N+1) (N+1) (by omega) κ hκ L G H B C u p hu hp
    (fun n hn => hcancel n (by omega))
  simpa only [show 2*(N+1)+1 = 2*N+3 by omega] using h

end EulerPacketResidual
end
end EulerChunkUnit


