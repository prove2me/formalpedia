-- Prove2me | Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
-- name    : EulerChunk3641_008e
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T07:01:44.737973+00:00
-- url     : https://prove2.me/theorems/3d16af75-e032-50cf-a03f-46f19e5ad308
-- title:
--   Euler blowup chunk 008e (#3641)
-- statement:
--   Chunk 008e of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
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
section EulerChunkUnit

/-! A genuine cylinder L² time derivative, together with its genuine angular
derivative, remains a genuine spatial L² derivative on every fixed phase graph. -/

noncomputable section

namespace EulerCylinderGraphTrace

open Set MeasureTheory Filter EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives
open scoped ContDiff Topology

variable (P : ℝ) [Fact (0 < P)]

theorem graph_hasDerivWithinAt
    (u v : ℝ → LiftL2 P) (f : ℝ → LiftDomain P → Vector3)
    (hf : ∀ r x, ContDiff ℝ ∞ (localFieldLift P (f r) x))
    (hu : ∀ r, (u r : LiftDomain P → Vector3) =ᵐ[liftMeasure P] f r)
    (hv : ∀ r, (v r : LiftDomain P → Vector3) =ᵐ[liftMeasure P]
      fieldDerivative P (0,1) (f r))
    (θ : Vector3 → AddCircle P) (hθ : Continuous θ)
    (w : ℝ → Lp Vector3 2 (volume : Measure Vector3))
    (hw : ∀ r, (w r : Vector3 → Vector3) =ᵐ[volume] fun x => f r (x,θ x))
    (g : LiftDomain P → Vector3) (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift P g x))
    (u' v' : LiftL2 P)
    (hu' : (u' : LiftDomain P → Vector3) =ᵐ[liftMeasure P] g)
    (hv' : (v' : LiftDomain P → Vector3) =ᵐ[liftMeasure P] fieldDerivative P (0,1) g)
    (w' : Lp Vector3 2 (volume : Measure Vector3))
    (hw' : (w' : Vector3 → Vector3) =ᵐ[volume] fun x => g (x,θ x))
    (s : Set ℝ) (t : ℝ)
    (hdu : HasDerivWithinAt u u' s t) (hdv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt w w' s t := by
  have hb (r : ℝ) : ‖slope w t r-w'‖^2 ≤
      (2/P)*‖slope u t r-u'‖^2+(2*P)*‖slope v t r-v'‖^2 := by
    simpa only [slope_def_module,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_def,
      Matrix.cons_val_succ] using graph_affine_norm_sq_le P ![f t,f r,g]
      (by intro i x; fin_cases i; exact hf t x; exact hf r x; exact hg x)
      ![u t,u r,u'] ![v t,v r,v']
      (by intro i; fin_cases i; exact hu t; exact hu r; exact hu')
      (by intro i; fin_cases i; exact hv t; exact hv r; exact hv') θ hθ
      ![w t,w r,w']
      (by intro i; fin_cases i; exact hw t; exact hw r; exact hw') (r-t)⁻¹
  have huLim := (hasDerivWithinAt_iff_tendsto_slope.mp hdu).sub_const u'
  have hvLim := (hasDerivWithinAt_iff_tendsto_slope.mp hdv).sub_const v'
  have hlim : Tendsto (fun r => (2/P)*‖slope u t r-u'‖^2+(2*P)*‖slope v t r-v'‖^2)
      (𝓝[s \ {t}] t) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero,add_zero] using
      ((huLim.norm.pow 2).const_mul (2/P)).add ((hvLim.norm.pow 2).const_mul (2*P))
  have hsq := squeeze_zero (fun r => sq_nonneg ‖slope w t r-w'‖) hb hlim
  rw [hasDerivWithinAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have hr := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hr

end EulerCylinderGraphTrace
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine Sobolev time derivatives of coherent towers pass to actual
spatial L² derivatives after restriction to any fixed phase graph. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerMetricTransport EulerTransportDerivatives
  EulerCylinderGraphTrace EulerVolterraConvolution
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)]
  (A B : EulerAllOrderCorrectionData.FieldTower P T)
  (f g : Icc (0 : ℝ) T → LiftDomain P → Vector3)
  (hf : ∀ t x, ContDiff ℝ ∞ (localFieldLift P (f t) x))
  (hg : ∀ t x, ContDiff ℝ ∞ (localFieldLift P (g t) x))
  (ha : ∀ t, (A.field t : LiftDomain P → Vector3) =ᵐ[liftMeasure P] f t)
  (hb : ∀ t, (B.field t : LiftDomain P → Vector3) =ᵐ[liftMeasure P] g t)
  (θ : Vector3 → AddCircle P) (hθ : Continuous θ)

theorem graphWordPath_hasDerivWithinAt (hT : 0 ≤ T) (n : ℕ) (w : Fin n → Fin 4)
    (t : Icc (0 : ℝ) T)
    (hd : HasDerivWithinAt (extendPath T hT (A.realization (n+1)))
      (B.realization (n+1) t) (Icc (0 : ℝ) T) t) :
    HasDerivWithinAt (extendPath T hT (A.graphWordPath f hf ha θ hθ n w))
      (B.graphWordPath g hg hb θ hθ n w t) (Icc (0 : ℝ) T) t := by
  refine graph_hasDerivWithinAt P
    (extendPath T hT (A.derivativeWordPath (n+1) n w (by omega)))
    (extendPath T hT (A.derivativeWordPath (n+1) (n+1) (Fin.cons 0 w) le_rfl))
    (fun r => iteratedFieldDerivative P w (f (projIcc 0 T hT r)))
    (fun r => iteratedFieldDerivative_smooth P w _ (hf (projIcc 0 T hT r)))
    (fun r => A.derivativeWordPath_ae f hf ha (n+1) n w (by omega) (projIcc 0 T hT r))
    (fun r => A.graphWord_angular_ae f hf ha n w (projIcc 0 T hT r)) θ hθ
    (extendPath T hT (A.graphWordPath f hf ha θ hθ n w))
    (fun r => A.graphWordPath_ae f hf ha θ hθ n w (projIcc 0 T hT r))
    (iteratedFieldDerivative P w (g t))
    (iteratedFieldDerivative_smooth P w _ (hg t))
    (B.derivativeWordPath (n+1) n w (by omega) t)
    (B.derivativeWordPath (n+1) (n+1) (Fin.cons 0 w) le_rfl t)
    (B.derivativeWordPath_ae g hg hb (n+1) n w (by omega) t)
    (B.graphWord_angular_ae g hg hb n w t)
    (B.graphWordPath g hg hb θ hθ n w t)
    (B.graphWordPath_ae g hg hb θ hθ n w t) (Icc (0 : ℝ) T) t ?_ ?_
  · exact (wordOperator P (⟨⟨n,by omega⟩,w⟩ : SobolevWord (n+1))).hasFDerivAt.comp_hasDerivWithinAt
      (t : ℝ) hd
  · exact (wordOperator P (⟨⟨n+1,by omega⟩,Fin.cons 0 w⟩ : SobolevWord (n+1))).hasFDerivAt.comp_hasDerivWithinAt
      (t : ℝ) hd

theorem graphWordPath_hasDerivAt (hT : 0 ≤ T) (n : ℕ) (w : Fin n → Fin 4)
    (t : ℝ) (ht : t ∈ Ioo 0 T)
    (hd : HasDerivAt (extendPath T hT (A.realization (n+1)))
      (B.realization (n+1) ⟨t,ht.1.le,ht.2.le⟩) t) :
    HasDerivAt (extendPath T hT (A.graphWordPath f hf ha θ hθ n w))
      (B.graphWordPath g hg hb θ hθ n w ⟨t,ht.1.le,ht.2.le⟩) t :=
  (A.graphWordPath_hasDerivWithinAt B f g hf hg ha hb θ hθ hT n w
    ⟨t,ht.1.le,ht.2.le⟩ hd.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end EulerAllOrderCorrectionData.FieldTower
end
end EulerChunkUnit

section EulerChunkUnit

/-! Canonical smooth pointwise representatives of any genuine all-order
field tower. All spatial regularity follows from its actual Sobolev jets. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSpatialSobolevInverse EulerSobolevPointEvaluation
  EulerSobolevJointEvaluation EulerSmoothPressureRepresentative EulerMetricTransport
  EulerVolterraConvolution
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : EulerAllOrderCorrectionData.FieldTower P T)

def spatialJet (q : ℕ) (t : Icc (0 : ℝ) T) :
    SpatialJet P standardDirection q (A.field t) :=
  A.value_eq q t ▸ toJet P (A.realization q t)

def pointField (t : Icc (0 : ℝ) T) (x : LiftDomain P) : Vector3 :=
  pointEvaluation P x (A.realization 3 t)

theorem pointField_ae (t : Icc (0 : ℝ) T) :
    (A.field t : LiftDomain P → Vector3) =ᵐ[liftMeasure P] A.pointField t := by
  have h := representative_ae P (A.realization 3 t)
  rw [A.value_eq] at h
  exact h

theorem pointField_joint_continuous : Continuous A.pointField.uncurry :=
  path_representative_joint_continuous P (A.realization 3)

theorem pointField_unique (t : Icc (0 : ℝ) T) (g : LiftDomain P → Vector3)
    (hg : Continuous g)
    (ha : (A.field t : LiftDomain P → Vector3) =ᵐ[liftMeasure P] g) :
    A.pointField t = g :=
  Measure.eq_of_ae_eq ((A.pointField_ae t).symm.trans ha)
    (Continuous.uncurry_left t A.pointField_joint_continuous) hg

theorem pointField_smooth (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (A.pointField t) x) := by
  obtain ⟨g,hg,ha⟩ := exists_smooth_representative P (A.field t) (fun q => A.spatialJet q t)
  rw [A.pointField_unique t g (smoothField_continuous P g hg) ha]
  exact hg x

theorem restrict_realization {p q : ℕ} (h : q ≤ p) (t : Icc (0 : ℝ) T) :
    restrictOperator P h (A.realization p t) = A.realization q t := by
  apply value_injective P
  simp only [value_restrictOperator,A.value_eq]

theorem pointField_eq_high (q : ℕ) (hq : 3 ≤ q) (t : Icc (0 : ℝ) T)
    (x : LiftDomain P) :
    A.pointField t x = pointEvaluation P x (restrictOperator P hq (A.realization q t)) :=
  congrArg (pointEvaluation P x) (A.restrict_realization hq t).symm

theorem pointField_hasDerivWithinAt (B : EulerAllOrderCorrectionData.FieldTower P T)
    (hT : 0 ≤ T) (t : Icc (0 : ℝ) T)
    (hd : HasDerivWithinAt (extendPath T hT (A.realization 3))
      (B.realization 3 t) (Icc (0 : ℝ) T) t) (x : LiftDomain P) :
    HasDerivWithinAt (fun r => A.pointField (projIcc 0 T hT r) x)
      (B.pointField t x) (Icc (0 : ℝ) T) t :=
  (pointEvaluation P x).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hd

end EulerAllOrderCorrectionData.FieldTower
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine derivative at one Sobolev order gives the same derivative at
all lower orders of the coherent towers. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set EulerCylinderSobolevSpace EulerVolterraConvolution

variable {P T : ℝ} [Fact (0 < P)]
  (A B : EulerAllOrderCorrectionData.FieldTower P T)

local instance restrictionGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace P q) := inferInstance
local instance restrictionSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace P q) := inferInstance
local instance restrictionTopology (q : ℕ) : TopologicalSpace (SobolevSpace P q) :=
  (inferInstance : PseudoMetricSpace (SobolevSpace P q)).toUniformSpace.toTopologicalSpace

theorem realization_hasDerivWithinAt_of_le {p q : ℕ} (h : q ≤ p)
    (hT : 0 ≤ T) (t : Icc (0 : ℝ) T)
    (hd : HasDerivWithinAt (extendPath T hT (A.realization p))
      (B.realization p t) (Icc (0 : ℝ) T) t) :
    HasDerivWithinAt (extendPath T hT (A.realization q))
      (B.realization q t) (Icc (0 : ℝ) T) t := by
  have hder : HasDerivWithinAt
      (fun r => restrictOperator P h (extendPath T hT (A.realization p) r))
      (restrictOperator P h (B.realization p t)) (Icc (0 : ℝ) T) t :=
    (restrictOperator P h).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hd
  have he : (fun r => restrictOperator P h (extendPath T hT (A.realization p) r)) =
      extendPath T hT (A.realization q) :=
    funext (fun r => A.restrict_realization h (projIcc 0 T hT r))
  rw [he,B.restrict_realization h t] at hder
  exact hder

theorem realization_hasDerivAt_of_le {p q : ℕ} (h : q ≤ p)
    (hT : 0 ≤ T) (t : Icc (0 : ℝ) T)
    (hd : HasDerivAt (extendPath T hT (A.realization p))
      (B.realization p t) t) :
    HasDerivAt (extendPath T hT (A.realization q)) (B.realization q t) t := by
  have hder : HasDerivAt
      (fun r => restrictOperator P h (extendPath T hT (A.realization p) r))
      (restrictOperator P h (B.realization p t)) t :=
    (restrictOperator P h).hasFDerivAt.comp_hasDerivAt (t : ℝ) hd
  have he : (fun r => restrictOperator P h (extendPath T hT (A.realization p) r)) =
      extendPath T hT (A.realization q) :=
    funext (fun r => A.restrict_realization h (projIcc 0 T hT r))
  rw [he,B.restrict_realization h t] at hder
  exact hder

end EulerAllOrderCorrectionData.FieldTower
end
end EulerChunkUnit

section EulerChunkUnit

/-! Canonical graph restrictions need no additional representative or
regularity assumptions beyond the actual all-order tower. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerMetricTransport EulerVolterraConvolution
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)]
  (A : EulerAllOrderCorrectionData.FieldTower P T)
  (θ : Vector3 → AddCircle P) (hθ : Continuous θ)

def canonicalGraphWordPath (n : ℕ) (w : Fin n → Fin 4) :
    C(Icc (0 : ℝ) T,Lp Vector3 2 (volume : Measure Vector3)) :=
  A.graphWordPath A.pointField A.pointField_smooth A.pointField_ae θ hθ n w

theorem canonicalGraphWordPath_ae (n : ℕ) (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    (A.canonicalGraphWordPath θ hθ n w t : Vector3 → Vector3) =ᵐ[volume]
      fun x => iteratedFieldDerivative P w (A.pointField t) (x,θ x) :=
  A.graphWordPath_ae A.pointField A.pointField_smooth A.pointField_ae θ hθ n w t

theorem canonicalGraphWordPath_norm_sq_le (n : ℕ) (w : Fin n → Fin 4)
    (t : Icc (0 : ℝ) T) :
    ‖A.canonicalGraphWordPath θ hθ n w t‖^2 ≤
      (2/P+2*P)*‖A.realization (n+1) t‖^2 :=
  A.graphWordPath_norm_sq_le A.pointField A.pointField_smooth A.pointField_ae θ hθ n w t

theorem canonicalGraphWordPath_norm_sq_le_high (n : ℕ) (w : Fin n → Fin 4)
    (q : ℕ) (hq : n+1 ≤ q) (t : Icc (0 : ℝ) T) :
    ‖A.canonicalGraphWordPath θ hθ n w t‖^2 ≤
      (2/P+2*P)*‖A.realization q t‖^2 := by
  have hn := restrictOperator_bound P hq (A.realization q t)
  rw [A.restrict_realization] at hn
  have hP : 0 < P := Fact.out
  exact (A.canonicalGraphWordPath_norm_sq_le θ hθ n w t).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity))

theorem canonicalGraphWordPath_hasDerivAt (B : EulerAllOrderCorrectionData.FieldTower P T)
    (hT : 0 ≤ T) (n : ℕ) (w : Fin n → Fin 4) (q : ℕ) (hq : n+1 ≤ q)
    (t : ℝ) (ht : t ∈ Ioo 0 T)
    (hd : HasDerivAt (extendPath T hT (A.realization q))
      (B.realization q ⟨t,ht.1.le,ht.2.le⟩) t) :
    HasDerivAt (extendPath T hT (A.canonicalGraphWordPath θ hθ n w))
      (B.canonicalGraphWordPath θ hθ n w ⟨t,ht.1.le,ht.2.le⟩) t :=
  A.graphWordPath_hasDerivAt B A.pointField B.pointField A.pointField_smooth B.pointField_smooth
    A.pointField_ae B.pointField_ae θ hθ hT n w t ht
    (A.realization_hasDerivAt_of_le B hq hT ⟨t,ht.1.le,ht.2.le⟩ hd)

end EulerAllOrderCorrectionData.FieldTower
end
end EulerChunkUnit

section EulerChunkUnit

/-! Continuous all-order realizations of the actual nonlinear source and time derivative. -/

noncomputable section

namespace EulerCorrectionAssembly

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAllOrderCorrectionData
  EulerCorrectionOperators EulerSobolevCoefficientPressure EulerInviscidSobolevEvolution

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

local instance sourceTowerGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance sourceTowerSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

theorem FiniteFamily.rawSourcePath_value_base (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.rawSourcePath period q hq t) =
      value period (F.rawSourcePath period 6 le_rfl t) := by
  exact Nat.le_induction (P := fun n hn => value period (F.rawSourcePath period n hn t) =
      value period (F.rawSourcePath period 6 le_rfl t)) rfl
    (fun n hn ih => (F.rawSourcePath_value_succ period C n hn t).trans ih) q hq

/-- One actual source field, represented continuously at every finite order. -/
def FiniteFamily.rawSourceTower (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) : FieldTower period T where
  field := (valueOperator period 6).compLeftContinuous ℝ (Icc (0 : ℝ) T)
    (F.rawSourcePath period 6 le_rfl)
  realization q := (restrictOperator period (by omega : q ≤ q+6)).compLeftContinuous ℝ
    (Icc (0 : ℝ) T) (F.rawSourcePath period (q+6) (by omega))
  value_eq q t := F.rawSourcePath_value_base period C (q+6) (by omega) t

theorem FiniteFamily.rawSourcePath_eq_realization (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    F.rawSourcePath period q hq t = (F.rawSourceTower period C).realization q t := by
  apply value_injective period
  exact (F.rawSourcePath_value_base period C q hq t).trans
    ((F.rawSourceTower period C).value_eq q t).symm

/-- The literal signed pressure equation defines a continuous all-order
field, subsequently identified with the genuine time derivative. -/
def FiniteFamily.timeDerivativeTower (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) : FieldTower period T where
  field := -(F.rawSourceTower period C).field -
    ⟨fun t => (A.metric.coefficient t).operator (F.commonPressure period t),
      A.metric_continuous.clm_apply (F.commonPressure period).continuous⟩
  realization q := -(F.rawSourceTower period C).realization q -
    ⟨fun t => coefficientSobolevOperator period (A.metric.jet q t)
        ((F.pressureTower period C).realization q t),
      (A.metric.continuous q).clm_apply ((F.pressureTower period C).realization q).continuous⟩
  value_eq q t := by
    change -value period ((F.rawSourceTower period C).realization q t) -
      value period (coefficientSobolevOperator period (A.metric.jet q t)
        ((F.pressureTower period C).realization q t)) = _
    rw [coefficientSobolevOperator_value, (F.rawSourceTower period C).value_eq,
      (F.pressureTower period C).value_eq]
    rfl

/-- The source returned by the constructed finite solver is exactly the
corresponding realization of the common derivative field. -/
theorem FiniteFamily.source_eq_timeDerivativeTower (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    ((A.atOrder period q).coefficients period hq).apply t (F.solution q hq t) =
      (F.timeDerivativeTower period C).realization q t := by
  rw [CorrectionData.source_sobolev]
  change -F.rawSourcePath period q hq t -
    coefficientSobolevOperator period (A.metric.jet q t) (F.signedPressurePath period q hq t) = _
  rw [F.rawSourcePath_eq_realization period C q hq t,
    F.signedPressurePath_eq_realization period C q hq]
  rfl

end EulerCorrectionAssembly

namespace EulerAllOrderDriftCorrection

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAllOrderCorrectionData
  EulerCorrectionOperators EulerVolterraConvolution EulerCorrectionAssembly

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

def Budget.rawSourceTower (B : Budget period hT A) : FieldTower period T :=
  (B.family period).rawSourceTower period (B.comparisonData period)

def Budget.timeDerivativeTower (B : Budget period hT A) : FieldTower period T :=
  (B.family period).timeDerivativeTower period (B.comparisonData period)

theorem Budget.rawSource_eq_realization (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    (A.atOrder period q).rawSource period hq t ((B.fieldTower period).realization (q+1) t) =
      (B.rawSourceTower period).realization q t := by
  rw [← B.solution_eq_realization period q hq]
  exact (B.family period).rawSourcePath_eq_realization period (B.comparisonData period) q hq t

theorem Budget.source_eq_timeDerivativeTower (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    ((A.atOrder period q).coefficients period hq).apply t
        ((B.fieldTower period).realization (q+1) t) =
      (B.timeDerivativeTower period).realization q t := by
  rw [← B.solution_eq_realization period q hq]
  exact (B.family period).source_eq_timeDerivativeTower period (B.comparisonData period) q hq t

/-- At every interior time, this continuous all-order field is the actual
time derivative of the constructed common correction. -/
theorem Budget.fieldTower_hasDerivAt_timeDerivativeTower (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le ((B.fieldTower period).realization q))
      ((B.timeDerivativeTower period).realization q ⟨t, ht.1.le, ht.2.le⟩) t := by
  simpa only [B.source_eq_timeDerivativeTower period q hq] using
    B.fieldTower_hasDerivAt period q hq t ht

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit


