-- Prove2me | Definitions.hex_b3.hex_ba.Def_EulerChunk3641_009c
-- name    : EulerChunk3641_009c
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T07:37:45.165538+00:00
-- url     : https://prove2.me/theorems/b3bae69d-34ba-5ca1-a56a-b12b605a2081
-- title:
--   Euler blowup chunk 009c (#3641)
-- statement:
--   Chunk 009c of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
import Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
import Definitions.hex_76.hex_03.Def_EulerChunk3641_008g
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

import Definitions.hex_c3.hex_f4.Def_EulerChunk3641_009
import Definitions.hex_61.hex_6f.Def_EulerChunk3641_009b
section EulerChunkUnit

/-! Actual bounded coefficient paths identified with the raw packet coefficients. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerBoundedFieldCalculus
  EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff BoundedContinuousFunction

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

structure MatrixCoefficient (T : ℝ) (raw : Domain → Space →L[ℝ] Space) where
  path : C(Icc (0 : ℝ) T,Space →ᵇ Space →L[ℝ] Space)
  orbit : ContDiff ℝ ∞ (translateCoefficientPath path)
  raw_eq : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = path t x

structure VectorCoefficient (T : ℝ) (raw : VectorField) where
  path : C(Icc (0 : ℝ) T,Space →ᵇ Space)
  orbit : ContDiff ℝ ∞ (translateCoefficientPath path)
  raw_eq : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = path t x

namespace MatrixCoefficient

variable {P T : ℝ} [Fact (0 < P)] {coef : Domain → Space →L[ℝ] Space} {raw : VectorField}

def multiply (A : MatrixCoefficient T coef) (G : Field P T raw) :
    Field P T (fun z => coef z (raw z)) :=
  G.multiply A.path A.orbit coef A.raw_eq

def adjoint (A : MatrixCoefficient T coef) :
    MatrixCoefficient T (fun z => (coef z).adjoint) where
  path := pathAdjointMap A.path
  orbit := by
    have he : translateCoefficientPath (pathAdjointMap A.path) =
        (pathAdjointMap (α := Space) (K := Icc (0 : ℝ) T) (U := Space) (E := Space)) ∘
          translateCoefficientPath A.path := by
      funext a
      apply ContinuousMap.ext
      intro t
      apply BoundedContinuousFunction.ext
      intro x
      rfl
    rw [he]
    exact (pathAdjointMap (α := Space) (K := Icc (0 : ℝ) T) (U := Space) (E := Space)).contDiff.comp A.orbit
  raw_eq t x θ := by rw [A.raw_eq]; rfl

end MatrixCoefficient

/-- This data is only regularity and literal identification of the three source coefficients. -/
structure CoefficientData (P T : ℝ) (O : Operators) where
  period_eq : O.period = P
  interval_eq : O.interval = Icc (0 : ℝ) T
  inverse : MatrixCoefficient T O.inverseFrame
  strain : MatrixCoefficient T O.strain
  normal : VectorCoefficient T O.normal

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! All-order spatial translation regularity uniformly over a compact parameter interval. -/

noncomputable section

namespace EulerMeanCoefficients

open EulerSmoothLimit MeasureTheory InnerProductSpace
open scoped ContDiff BoundedContinuousFunction

universe u v w

section Mapping

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]

private local instance : NormedAddCommGroup (Space →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ V) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ W) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ W) := inferInstance

def mapCoefficientPath (L : V →L[ℝ] W) : C(K, Space →ᵇ V) →L[ℝ] C(K, Space →ᵇ W) :=
  (L.compLeftContinuousBounded Space).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem mapCoefficientPath_apply (L : V →L[ℝ] W)
    (A : C(K, Space →ᵇ V)) (t : K) (x : Space) : mapCoefficientPath L A t x = L (A t x) := rfl

end Mapping

/-- Actual coefficient jets, continuous in the uniform time-path norm at every fixed spatial order. -/
structure SmoothCoefficientPath (K : Type u) [TopologicalSpace K] [CompactSpace K]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : C(K, Space →ᵇ V)
  smooth : ∀ t, ContDiff ℝ ∞ (field t : Space → V)
  jet : (n : ℕ) → C(K, Space →ᵇ (Space [×n]→L[ℝ] V))
  jet_eq : ∀ n t x, jet n t x = iteratedFDeriv ℝ n (field t : Space → V) x

namespace SmoothCoefficientPath

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (Space →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ V) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ (Space →L[ℝ] V)) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ (Space →L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (Space →ᵇ (Space [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (Space →ᵇ (Space [×n]→L[ℝ] V)) := inferInstance

def derivativeField (A : SmoothCoefficientPath K V) : C(K, Space →ᵇ (Space →L[ℝ] V)) :=
  mapCoefficientPath
    (continuousMultilinearCurryFin1 ℝ Space V).toContinuousLinearEquiv.toContinuousLinearMap (A.jet 1)

theorem derivativeField_eq (A : SmoothCoefficientPath K V) (t : K) (x : Space) :
    A.derivativeField t x = fderiv ℝ (A.field t : Space → V) x := by
  change continuousMultilinearCurryFin1 ℝ Space V (A.jet 1 t x) = _
  rw [A.jet_eq]
  apply ContinuousLinearMap.ext
  intro a
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  simp

def derivativeJet (A : SmoothCoefficientPath K V) (n : ℕ) :
    C(K, Space →ᵇ (Space [×n]→L[ℝ] (Space →L[ℝ] V))) :=
  mapCoefficientPath (K := K) (V := Space [×(n+1)]→L[ℝ] V)
    (W := Space [×n]→L[ℝ] (Space →L[ℝ] V))
    (continuousMultilinearCurryRightEquiv' ℝ n Space V).toContinuousLinearEquiv.toContinuousLinearMap
      (A.jet (n+1))

theorem derivativeJet_eq (A : SmoothCoefficientPath K V) (n : ℕ) (t : K) (x : Space) :
    A.derivativeJet n t x = iteratedFDeriv ℝ n (fderiv ℝ (A.field t : Space → V)) x := by
  change continuousMultilinearCurryRightEquiv' ℝ n Space V (A.jet (n+1) t x) = _
  rw [A.jet_eq, iteratedFDeriv_succ_eq_comp_right]
  exact (continuousMultilinearCurryRightEquiv' ℝ n Space V).apply_symm_apply _

def derivative (A : SmoothCoefficientPath K V) : SmoothCoefficientPath K (Space →L[ℝ] V) where
  field := A.derivativeField
  smooth t := by
    have he : (A.derivativeField t : Space → Space →L[ℝ] V) =
        fderiv ℝ (A.field t : Space → V) := funext (A.derivativeField_eq t)
    rw [he]
    exact (A.smooth t).fderiv_right (m := ∞) (by simp)
  jet := A.derivativeJet
  jet_eq n t x := by
    have he : (A.derivativeField t : Space → Space →L[ℝ] V) =
        fderiv ℝ (A.field t : Space → V) := funext (A.derivativeField_eq t)
    rw [he]
    exact A.derivativeJet_eq n t x

theorem translation_hasFDerivAt (A : SmoothCoefficientPath K V) (a : Space) :
    HasFDerivAt (translateCoefficientPath A.field)
      (pathDerivativeMap (translateCoefficientPath A.derivative.field a)) a := by
  apply translateCoefficientPath_hasFDerivAt A.field A.derivative.field A.smooth
    A.derivativeField_eq ‖A.jet 2‖ (norm_nonneg _)
  intro t x
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, ← A.jet_eq]
  exact ((A.jet 2 t).norm_coe_le_norm x).trans ((A.jet 2).norm_coe_le_norm t)

theorem translation_fderiv (A : SmoothCoefficientPath K V) :
    fderiv ℝ (translateCoefficientPath A.field) =
      fun a => pathDerivativeBundling (translateCoefficientPath A.derivative.field a) :=
  funext (fun a => (A.translation_hasFDerivAt a).fderiv)

private theorem translation_contDiff_nat_aux (n : ℕ) :
    ∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothCoefficientPath K V),
      ContDiff ℝ n (translateCoefficientPath A.field) := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun a => (A.translation_hasFDerivAt a).continuousAt))
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a => (A.translation_hasFDerivAt a).differentiableAt, by simp, ?_⟩
    rw [A.translation_fderiv]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : ℕ∞ω))
      (E := C(K, Space →ᵇ (Space →L[ℝ] V))) (F := Space →L[ℝ] C(K, Space →ᵇ V))
      (pathDerivativeBundling (K := K) (V := V))).comp
      (ih (Space →L[ℝ] V) A.derivative)

/-- Smoothness in the spatial translation parameter holds in the uniform time-path topology. -/
theorem translation_contDiff (A : SmoothCoefficientPath K V) :
    ContDiff ℝ ∞ (translateCoefficientPath A.field) :=
  contDiff_infty.mpr (fun n => translation_contDiff_nat_aux n V A)

end SmoothCoefficientPath

end EulerMeanCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual derivatives and factorial bounds for the translated multiplication operators. -/

noncomputable section

namespace EulerMeanCoefficients

open EulerSmoothLimit MeasureTheory InnerProductSpace
open scoped ContDiff BoundedContinuousFunction

section BoundedFields

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Evaluating a parameter derivative gives the ordinary spatial derivative at the translated point. -/
theorem BoundedSmoothField.iteratedFDeriv_translation_apply (A : BoundedSmoothField V)
    (n : ℕ) (a x : Space) (v : Fin n → Space) :
    (iteratedFDeriv ℝ n (translated A.field) a v) x =
      iteratedFDeriv ℝ n (A.field : Space → V) (x+a) v := by
  let ev : (Space →ᵇ V) →L[ℝ] V := BoundedContinuousFunction.evalCLM ℝ x
  have he := ContinuousLinearMap.iteratedFDeriv_comp_left (𝕜 := ℝ)
    (E := Space) (F := Space →ᵇ V) (G := V) ev
    (A.translation_contDiff.contDiffAt (x := a)) (i := n) ENat.LEInfty.out
  have hv := congrArg (fun L : Space [×n]→L[ℝ] V => L v) he
  change iteratedFDeriv ℝ n (fun b => A.field (x+b)) a v =
    (iteratedFDeriv ℝ n (translated A.field) a v) x at hv
  rw [iteratedFDeriv_comp_add_left] at hv
  exact hv.symm

/-- Passing from pointwise spatial bounds to parameter derivatives in sup norm costs no constant. -/
theorem BoundedSmoothField.norm_iteratedFDeriv_translation_le (A : BoundedSmoothField V)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖iteratedFDeriv ℝ n (A.field : Space → V) x‖ ≤ C) (a : Space) :
    ‖iteratedFDeriv ℝ n (translated A.field) a‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (by positivity))).2
  intro x
  rw [A.iteratedFDeriv_translation_apply]
  exact ((iteratedFDeriv ℝ n (A.field : Space → V) (x+a)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hbound (x+a)) (by positivity))

end BoundedFields

private local instance : NormedAddCommGroup Field := inferInstance
private local instance : NormedSpace ℝ Field := inferInstance
private local instance : NormedAddCommGroup (EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2) := inferInstance
private local instance : NormedSpace ℝ (EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2) := inferInstance

theorem multiplierMap_norm_le_one : ‖multiplierMap‖ ≤ 1 :=
  multiplierMap.opNorm_le_bound zero_le_one (fun A => by
    simpa only [one_mul, multiplierMap_apply] using multiplier_norm_le A)

theorem multiplierTranslation_contDiff (A : BoundedSmoothField (Space →L[ℝ] Space)) :
    ContDiff ℝ ∞ (fun a => multiplier (translated A.field a)) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Field)
    (F := EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2) multiplierMap).comp A.translation_contDiff

theorem norm_iteratedFDeriv_multiplierTranslation_le
    (A : BoundedSmoothField (Space →L[ℝ] Space)) (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖iteratedFDeriv ℝ n (A.field : Space → Space →L[ℝ] Space) x‖ ≤ C)
    (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b => multiplier (translated A.field b)) a‖ ≤ C := by
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := Space)
    (F := Field) (G := EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2)
    multiplierMap (A.translation_contDiff.contDiffAt (x := a)) (n := n) ENat.LEInfty.out
  exact h.trans ((mul_le_mul_of_nonneg_right multiplierMap_norm_le_one (norm_nonneg _)).trans
    (by simpa only [one_mul] using A.norm_iteratedFDeriv_translation_le n C hC hbound a))

end EulerMeanCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine matrix-frame identities induce the operator identities used by the mean inverse. -/

noncomputable section

namespace EulerMeanCoefficients

open MeasureTheory InnerProductSpace Set EulerSmoothLimit EulerMeanSolenoidal
  EulerLiftedPressure
open scoped BoundedContinuousFunction NNReal

private local instance : NormedAddCommGroup Field := inferInstance
private local instance : NormedSpace ℝ Field := inferInstance

def adjointField (A : Field) : Field :=
  (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space)).compLeftContinuousBounded Space A

@[simp] theorem adjointField_apply (A : Field) (x : Space) :
    adjointField A x = (A x).adjoint := rfl

theorem multiplier_adjointField (A : Field) : multiplier (adjointField A) = (multiplier A).adjoint :=
  multiplier_adjoint A (adjointField A) (fun _ => rfl)

theorem operatorPath_comp (T : ℝ) (A B C : C(Icc (0 : ℝ) T, Field))
    (hABC : ∀ t x v, C t x v = A t x (B t x v)) :
    ∀ t (u : L2), operatorPath T C t u = operatorPath T A t (operatorPath T B t u) := by
  intro t u
  apply Lp.ext
  filter_upwards [multiplier_ae (C t) u, multiplier_ae (A t) (multiplier (B t) u),
    multiplier_ae (B t) u] with x hc ha hb
  change (multiplier (C t) u) x = (multiplier (A t) (multiplier (B t) u)) x
  rw [hc, ha, hb, hABC]

theorem operatorPath_neg_comp (T : ℝ) (A B C : C(Icc (0 : ℝ) T, Field))
    (hABC : ∀ t x v, C t x v = -(A t x (B t x v))) :
    ∀ t (u : L2), operatorPath T C t u = -(operatorPath T A t (operatorPath T B t u)) := by
  intro t u
  apply Lp.ext
  filter_upwards [multiplier_ae (C t) u, multiplier_ae (A t) (multiplier (B t) u),
    multiplier_ae (B t) u, Lp.coeFn_neg (multiplier (A t) (multiplier (B t) u))]
    with x hc ha hb hn
  change (multiplier (C t) u) x = (-(multiplier (A t) (multiplier (B t) u))) x
  rw [hc, hn]
  simp only [Pi.neg_apply]
  rw [ha, hb, hABC]

theorem operatorPath_identity_at (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) (t : Icc (0 : ℝ) T)
    (hA : ∀ x v, A t x v = v) : operatorPath T A t = ContinuousLinearMap.id ℝ L2 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [multiplier_ae (A t) u] with x hx
  exact hx.trans (hA x (u x))

theorem operatorPath_initial_coefficient (T : ℝ) (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, Field)) (M : Field)
    (hAM : ∀ x, A ⟨0, le_rfl, hT⟩ x = M x) (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C) :
    operatorPath T A ⟨0, le_rfl, hT⟩ =
      coefficientOperator M M.continuous.aestronglyMeasurable C hC := by
  have he : A ⟨0, le_rfl, hT⟩ = M := BoundedContinuousFunction.ext hAM
  change multiplier (A ⟨0, le_rfl, hT⟩) = _
  rw [he]
  exact multiplier_eq_coefficientOperator M C hC

theorem operatorPath_norm_le (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) :
    ‖operatorPath T A‖ ≤ ‖A‖ := by
  apply (ContinuousMap.norm_le (operatorPath T A) (norm_nonneg A)).2
  intro t
  exact (multiplier_norm_le (A t)).trans (A.norm_coe_le_norm t)

theorem operatorPath_norm_le_of_pointwise (T : ℝ) (A : C(Icc (0 : ℝ) T, Field))
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ t x, ‖A t x‖ ≤ C) : ‖operatorPath T A‖ ≤ C := by
  apply (operatorPath_norm_le T A).trans
  apply (ContinuousMap.norm_le A hC).2
  intro t
  exact (BoundedContinuousFunction.norm_le hC).2 (hA t)

end EulerMeanCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniform time-path bounds for actual spatial derivatives of the multiplication operators. -/

noncomputable section

namespace EulerMeanCoefficients

open EulerSmoothLimit EulerMeanSolenoidal MeasureTheory InnerProductSpace Set
open scoped ContDiff BoundedContinuousFunction

section Paths

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (Space →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ V) := inferInstance

theorem SmoothCoefficientPath.iteratedFDeriv_translation_apply (A : SmoothCoefficientPath K V)
    (n : ℕ) (a : Space) (t : K) (x : Space) (v : Fin n → Space) :
    (iteratedFDeriv ℝ n (translateCoefficientPath A.field) a v) t x =
      iteratedFDeriv ℝ n (A.field t : Space → V) (x+a) v := by
  let ev : C(K, Space →ᵇ V) →L[ℝ] V :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp (ContinuousMap.evalCLM ℝ t)
  have he := ContinuousLinearMap.iteratedFDeriv_comp_left (𝕜 := ℝ)
    (E := Space) (F := C(K, Space →ᵇ V)) (G := V) ev
    (A.translation_contDiff.contDiffAt (x := a)) (i := n) ENat.LEInfty.out
  have hv := congrArg (fun L : Space [×n]→L[ℝ] V => L v) he
  change iteratedFDeriv ℝ n (fun b => A.field t (x+b)) a v =
    (iteratedFDeriv ℝ n (translateCoefficientPath A.field) a v) t x at hv
  rw [iteratedFDeriv_comp_add_left] at hv
  exact hv.symm

/-- A pointwise coefficient-derivative bound is a bound in the actual uniform path norm. -/
theorem SmoothCoefficientPath.norm_iteratedFDeriv_translation_le (A : SmoothCoefficientPath K V)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t x, ‖iteratedFDeriv ℝ n (A.field t : Space → V) x‖ ≤ C) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath A.field) a‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg hC (by positivity))).2
  intro t
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (by positivity))).2
  intro x
  rw [A.iteratedFDeriv_translation_apply]
  exact ((iteratedFDeriv ℝ n (A.field t : Space → V) (x+a)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hbound t (x+a)) (by positivity))

end Paths

private local instance : NormedAddCommGroup Field := inferInstance
private local instance : NormedSpace ℝ Field := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance

def operatorPathMap (T : ℝ) : C(Icc (0 : ℝ) T, Field) →L[ℝ]
    C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) :=
  multiplierMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)

@[simp] theorem operatorPathMap_apply (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) :
    operatorPathMap T A = operatorPath T A := rfl

theorem operatorPathMap_norm_le_one (T : ℝ) : ‖operatorPathMap T‖ ≤ 1 := by
  apply (operatorPathMap T).opNorm_le_bound zero_le_one
  intro A
  simpa only [one_mul, operatorPathMap_apply] using operatorPath_norm_le T A

theorem operatorPathTranslation_contDiff (T : ℝ)
    (A : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)) :
    ContDiff ℝ ∞ (fun a => operatorPath T (translatedPath T A.field a)) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) T, Field)) (F := C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (operatorPathMap T)).comp A.translation_contDiff

/-- The true parameter derivatives of the operator path inherit the exact pointwise bounds. -/
theorem norm_iteratedFDeriv_operatorPathTranslation_le (T : ℝ)
    (A : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t x, ‖iteratedFDeriv ℝ n (A.field t : Space → Space →L[ℝ] Space) x‖ ≤ C)
    (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b => operatorPath T (translatedPath T A.field b)) a‖ ≤ C := by
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := Space)
    (F := C(Icc (0 : ℝ) T, Field)) (G := C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (operatorPathMap T) (A.translation_contDiff.contDiffAt (x := a)) (n := n) ENat.LEInfty.out
  exact h.trans ((mul_le_mul_of_nonneg_right (operatorPathMap_norm_le_one T) (norm_nonneg _)).trans
    (by simpa only [one_mul] using A.norm_iteratedFDeriv_translation_le n C hC hbound a))

end EulerMeanCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuinely smooth bounded-coefficient translation orbit supplies
actual bounded spatial derivatives, continuously over the time parameter. -/

noncomputable section

namespace EulerMeanCoefficients

open EulerSmoothLimit ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (Space →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ V) := inferInstance
private local instance : NormedAddCommGroup C(K, Space →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ C(K, Space →ᵇ V) := inferInstance

theorem coefficientOrbit_smooth (A : C(K, Space →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (t : K) :
    ContDiff ℝ ∞ (A t : Space → V) := by
  let ev : C(K, Space →ᵇ V) →L[ℝ] V :=
    (BoundedContinuousFunction.evalCLM ℝ (0 : Space)).comp (ContinuousMap.evalCLM ℝ t)
  have h := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K, Space →ᵇ V)) (F := V) ev).comp hA
  change ContDiff ℝ ∞ (fun a : Space => A t (0+a)) at h
  simpa only [zero_add] using h

theorem coefficientOrbit_iteratedFDeriv_apply (A : C(K, Space →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
    (n : ℕ) (a : Space) (t : K) (x : Space) (v : Fin n → Space) :
    (iteratedFDeriv ℝ n (translateCoefficientPath A) a v) t x =
      iteratedFDeriv ℝ n (A t : Space → V) (x+a) v := by
  let ev : C(K, Space →ᵇ V) →L[ℝ] V :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp (ContinuousMap.evalCLM ℝ t)
  have he := ContinuousLinearMap.iteratedFDeriv_comp_left (𝕜 := ℝ)
    (E := Space) (F := C(K, Space →ᵇ V)) (G := V) ev
    (hA.contDiffAt (x := a)) (i := n) ENat.LEInfty.out
  have hv := congrArg (fun L : Space [×n]→L[ℝ] V => L v) he
  change iteratedFDeriv ℝ n (fun b => A t (x+b)) a v =
    (iteratedFDeriv ℝ n (translateCoefficientPath A) a v) t x at hv
  rw [iteratedFDeriv_comp_add_left] at hv
  exact hv.symm

theorem coefficientOrbit_fderiv_apply (A : C(K, Space →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
    (a v : Space) (t : K) (x : Space) :
    (fderiv ℝ (translateCoefficientPath A) a v) t x =
      fderiv ℝ (A t : Space → V) (x+a) v := by
  simpa only [iteratedFDeriv_one_apply] using
    coefficientOrbit_iteratedFDeriv_apply A hA 1 a t x (fun _ => v)

/-- The derivative is itself an actual continuous path of bounded fields. -/
def orbitDerivativePath (A : C(K, Space →ᵇ V)) (v : Space) : C(K, Space →ᵇ V) :=
  fderiv ℝ (translateCoefficientPath A) 0 v

theorem orbitDerivativePath_apply (A : C(K, Space →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (v : Space) (t : K) (x : Space) :
    orbitDerivativePath A v t x = fderiv ℝ (A t : Space → V) x v := by
  unfold orbitDerivativePath
  simpa only [add_zero] using coefficientOrbit_fderiv_apply A hA 0 v t x

theorem orbitDerivativePath_translation (A : C(K, Space →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (v a : Space) :
    translateCoefficientPath (orbitDerivativePath A v) a =
      fderiv ℝ (translateCoefficientPath A) a v := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  change orbitDerivativePath A v t (x+a) = _
  rw [orbitDerivativePath_apply A hA,coefficientOrbit_fderiv_apply A hA]

theorem orbitDerivativePath_orbit (A : C(K, Space →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (v : Space) :
    ContDiff ℝ ∞ (translateCoefficientPath (orbitDerivativePath A v)) := by
  have he : translateCoefficientPath (orbitDerivativePath A v) =
      fun a => fderiv ℝ (translateCoefficientPath A) a v :=
    funext (orbitDerivativePath_translation A hA v)
  rw [he]
  exact (hA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- A single genuine Banach-space derivative at zero controls the spatial
derivative uniformly at every time and spatial point. -/
theorem coefficientOrbit_norm_iteratedFDeriv_le (A : C(K, Space →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (n : ℕ) (t : K) (x : Space) :
    ‖iteratedFDeriv ℝ n (A t : Space → V) x‖ ≤
      ‖iteratedFDeriv ℝ n (translateCoefficientPath A) 0‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  have he := coefficientOrbit_iteratedFDeriv_apply A hA n 0 t x v
  simp only [add_zero] at he
  rw [← he]
  exact (((iteratedFDeriv ℝ n (translateCoefficientPath A) 0 v t).norm_coe_le_norm x).trans
    ((iteratedFDeriv ℝ n (translateCoefficientPath A) 0 v).norm_coe_le_norm t)).trans
      ((iteratedFDeriv ℝ n (translateCoefficientPath A) 0).le_opNorm v)

end EulerMeanCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine bounded smooth cylinder coefficients and all their derivative
jets are constructed from the actual coefficient translation orbit. -/

noncomputable section

namespace EulerCoefficientPath

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMeanCoefficients EulerMetricTransport EulerTransportDerivatives
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerLpCylinderRectangular
open scoped ContDiff BoundedContinuousFunction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (Space →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ V) := inferInstance

theorem cylinder_norm_iteratedFDeriv_le (P : ℝ) (A : C(K, Space →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
    (n : ℕ) (t : K) (x : LiftDomain P) (y : LiftTangent) :
    ‖iteratedFDeriv ℝ n (localFieldLift P (fun z : LiftDomain P => A t z.1) x) y‖ ≤
      ‖iteratedFDeriv ℝ n (translateCoefficientPath A) 0‖ := by
  let f : Space → V := fun z => A t (x.1+z)
  have hf : ContDiff ℝ ∞ f :=
    (coefficientOrbit_smooth A hA t).comp (contDiff_const.add contDiff_id)
  have he : localFieldLift P (fun z : LiftDomain P => A t z.1) x =
      f ∘ (ContinuousLinearMap.fst ℝ Space ℝ) := rfl
  rw [he,(ContinuousLinearMap.fst ℝ Space ℝ).iteratedFDeriv_comp_right hf y ENat.LEInfty.out]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f y.1‖ * ∏ _i : Fin n, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun _ _ => ContinuousLinearMap.norm_fst_le ℝ Space ℝ)
    _ = ‖iteratedFDeriv ℝ n f y.1‖ := by simp only [Finset.prod_const_one,mul_one]
    _ = ‖iteratedFDeriv ℝ n (A t : Space → V) (x.1+y.1)‖ := by
      dsimp only [f]
      rw [iteratedFDeriv_comp_add_left]
    _ ≤ _ := coefficientOrbit_norm_iteratedFDeriv_le A hA n t (x.1+y.1)

theorem cylinder_fieldDerivative (P : ℝ) (A : C(K, Space →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
    (t : K) (v : LiftTangent) (x : LiftDomain P) :
    fieldDerivative P v (fun z : LiftDomain P => A t z.1) x =
      orbitDerivativePath A v.1 t x.1 := by
  rw [orbitDerivativePath_apply A hA]
  have hi : HasFDerivAt (fun h : LiftTangent => x.1+h.1)
      (ContinuousLinearMap.fst ℝ Space ℝ) 0 :=
    (hasFDerivAt_fst : HasFDerivAt (Prod.fst : LiftTangent → Space)
      (ContinuousLinearMap.fst ℝ Space ℝ) 0).const_add x.1
  have hd := ((coefficientOrbit_smooth A hA t).differentiable (by simp)
    (x.1+(0 : LiftTangent).1)).hasFDerivAt.comp (0 : LiftTangent) hi
  have he := congrArg (fun L : LiftTangent →L[ℝ] V => L v) hd.fderiv
  change (fderiv ℝ (fun h : LiftTangent => A t (x.1+h.1)) 0) v = _
  simpa only [Function.comp_def,Prod.fst_zero,add_zero,comp_apply,
    ContinuousLinearMap.coe_fst'] using he

end General

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

section Basic

variable (P : ℝ) [Fact (0 < P)]
  (A : C(K, Space →ᵇ Space →L[ℝ] Space))
  (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

def smoothCoefficient (t : K) : SmoothCoefficient P where
  coefficient x := A t x.1
  smooth x := (coefficientOrbit_smooth A hA t).comp (contDiff_const.add contDiff_fst)
  bound := ‖A t‖₊
  norm_bound x := (A t).norm_coe_le_norm x.1
  firstBound := ‖iteratedFDeriv ℝ 1 (translateCoefficientPath A) 0‖₊
  norm_first x := by
    rw [← norm_iteratedFDeriv_one]
    exact cylinder_norm_iteratedFDeriv_le P A hA 1 t x 0
  secondBound := ‖iteratedFDeriv ℝ 2 (translateCoefficientPath A) 0‖₊
  norm_second x y := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact cylinder_norm_iteratedFDeriv_le P A hA 2 t x y

omit [Fact (0 < P)] in
@[simp] theorem smoothCoefficient_apply (t : K) (x : LiftDomain P) :
    (smoothCoefficient P A hA t).coefficient x = A t x.1 := rfl

end Basic

def coefficientJet (P : ℝ) [Fact (0 < P)]
    (A : C(K, Space →ᵇ Space →L[ℝ] Space))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (q : ℕ) (t : K) :
    CoefficientJet P standardDirection q (smoothCoefficient P A hA t) :=
  match q with
  | 0 => .zero _
  | n+1 => .succ
      (fun i => smoothCoefficient P (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit A hA (standardDirection i).1) t)
      (fun i => coefficientJet P (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit A hA (standardDirection i).1) n t)
      (fun i x => (cylinder_fieldDerivative P A hA t (standardDirection i) x).symm)

variable (P : ℝ) [Fact (0 < P)]
  (A : C(K, Space →ᵇ Space →L[ℝ] Space))
  (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

theorem smoothCoefficient_operator (t : K) :
    (smoothCoefficient P A hA t).operator = fullOperatorMap P (A t) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(smoothCoefficient P A hA t).operator_ae f,
    EulerLpOperatorField.full_ae (liftMeasure P) (EulerLpCylinderTranslation.fieldLift P (A t)) f]
    with x h₁ h₂
  exact h₁.trans h₂.symm

theorem smoothCoefficient_operator_continuous :
    Continuous (fun t => (smoothCoefficient P A hA t).operator) := by
  simp_rw [smoothCoefficient_operator]
  exact (fullOperatorMap P).continuous.comp A.continuous

end EulerCoefficientPath
end
end EulerChunkUnit

section EulerChunkUnit

/-! Operator-norm continuity into a finite Sobolev space is equivalent
to continuity of all its actual derivative-coordinate operators. -/

noncomputable section

namespace EulerCylinderSobolevSpace

open EulerLiftedGradientSpace

variable (P : ℝ) [Fact (0 < P)] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def wordComposition (q : ℕ) (A : E →L[ℝ] SobolevSpace P q) :
    SobolevWord q → E →L[ℝ] LiftL2 P := fun w => (wordOperator P w).comp A

theorem norm_wordComposition (q : ℕ) (A : E →L[ℝ] SobolevSpace P q) :
    ‖wordComposition P q A‖ = ‖A‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr
    intro w
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro u
    exact (word_norm_le P (A u) w).trans (A.le_opNorm u)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    change ‖(A u).val‖ ≤ ‖wordComposition P q A‖*‖u‖
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg u))).mpr
    intro w
    exact ((wordComposition P q A w).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm (wordComposition P q A) w) (norm_nonneg u))

theorem wordComposition_isometry (q : ℕ) :
    Isometry (wordComposition (E := E) P q) := by
  apply Isometry.of_dist_eq
  intro A B
  rw [dist_eq_norm,dist_eq_norm]
  have he : wordComposition P q A-wordComposition P q B = wordComposition P q (A-B) := by
    funext w
    apply ContinuousLinearMap.ext
    intro u
    rfl
  rw [he,norm_wordComposition]

theorem continuous_of_wordCompositions {K : Type*} [TopologicalSpace K]
    (q : ℕ) (A : K → E →L[ℝ] SobolevSpace P q)
    (hA : ∀ w : SobolevWord q, Continuous (fun t => (wordOperator P w).comp (A t))) :
    Continuous A :=
  (wordComposition_isometry (E := E) P q).comp_continuous_iff.mp (continuous_pi hA)

theorem continuous_of_valueComposition {K : Type*} [TopologicalSpace K]
    (A : K → E →L[ℝ] SobolevSpace P 0)
    (hA : Continuous (fun t => (valueOperator P 0).comp (A t))) : Continuous A := by
  apply continuous_of_wordCompositions P 0 A
  rintro ⟨⟨n,hn⟩,w⟩
  have hn0 : n=0 := by omega
  subst n
  have hw : w=Fin.elim0 := Subsingleton.elim _ _
  subst w
  exact hA

theorem continuous_of_value_and_derivatives {K : Type*} [TopologicalSpace K]
    (q : ℕ) (A : K → E →L[ℝ] SobolevSpace P (q+1))
    (hA : Continuous (fun t => (valueOperator P (q+1)).comp (A t)))
    (hD : ∀ i : Fin 4, Continuous (fun t => (derivativeOperator P q i).comp (A t))) :
    Continuous A := by
  apply continuous_of_wordCompositions P (q+1) A
  rintro ⟨⟨n,hn⟩,w⟩
  cases n with
  | zero =>
    have hw : w=Fin.elim0 := Subsingleton.elim _ _
    subst w
    exact hA
  | succ n =>
    let w₀ : SobolevWord q := ⟨⟨n,by omega⟩,Fin.init w⟩
    let i : Fin 4 := w (Fin.last n)
    have he : wordOperator P ⟨⟨n+1,hn⟩,w⟩ =
        (wordOperator P w₀).comp (derivativeOperator P q i) := by
      apply ContinuousLinearMap.ext
      intro u
      change u.val ⟨⟨n+1,hn⟩,w⟩ = u.val (derivativeIndex i w₀)
      simp only [derivativeIndex,w₀,i,Fin.snoc_init_self]
    rw [he]
    simpa only [ContinuousLinearMap.comp_assoc] using
      (hD i).const_clm_comp (wordOperator P w₀)

end EulerCylinderSobolevSpace
end
end EulerChunkUnit

section EulerChunkUnit

/-! The constructed coefficient jets act continuously in operator norm
on every finite cylinder Sobolev space. -/

noncomputable section

namespace EulerCoefficientPath

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMeanCoefficients EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerSobolevCoefficientPressure

open scoped ContDiff BoundedContinuousFunction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

variable (P : ℝ) [Fact (0 < P)]
  (A : C(K, Space →ᵇ Space →L[ℝ] Space))
  (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

def sobolevOperator (q : ℕ) (t : K) : SobolevSpace P q →L[ℝ] SobolevSpace P q :=
  coefficientSobolevOperator P (coefficientJet P A hA q t)

@[simp] theorem sobolevOperator_value (q : ℕ) (t : K) (u : SobolevSpace P q) :
    value P (sobolevOperator P A hA q t u) =
      (smoothCoefficient P A hA t).operator (value P u) :=
  coefficientSobolevOperator_value P (coefficientJet P A hA q t) u

theorem sobolevOperator_value_comp (q : ℕ) (t : K) :
    (valueOperator P q).comp (sobolevOperator P A hA q t) =
      (smoothCoefficient P A hA t).operator.comp (valueOperator P q) := by
  apply ContinuousLinearMap.ext
  intro u
  exact sobolevOperator_value P A hA q t u

theorem sobolevOperator_derivative (q : ℕ) (t : K) (i : Fin 4)
    (u : SobolevSpace P (q+1)) :
    derivativeOperator P q i (sobolevOperator P A hA (q+1) t u) =
      sobolevOperator P A hA q t (derivativeOperator P q i u) +
      sobolevOperator P (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit A hA (standardDirection i).1) q t (truncateOperator P q u) := by
  apply value_injective P
  have h₁ := derivativeOperator_hasDerivAt P i (sobolevOperator P A hA (q+1) t u)
  rw [sobolevOperator_value] at h₁
  have h₂ := (smoothCoefficient P A hA t).product_hasDerivAt
    (smoothCoefficient P (orbitDerivativePath A (standardDirection i).1)
      (orbitDerivativePath_orbit A hA (standardDirection i).1) t)
    (standardDirection i) (fun x => (cylinder_fieldDerivative P A hA t (standardDirection i) x).symm)
    (value P u) (value P (derivativeOperator P q i u)) (derivativeOperator_hasDerivAt P i u)
  change value P (derivativeOperator P q i (sobolevOperator P A hA (q+1) t u)) =
    value P (sobolevOperator P A hA q t (derivativeOperator P q i u)) +
    value P (sobolevOperator P (orbitDerivativePath A (standardDirection i).1)
      (orbitDerivativePath_orbit A hA (standardDirection i).1) q t (truncateOperator P q u))
  simp only [sobolevOperator_value,value_truncateOperator]
  exact h₁.unique h₂

theorem sobolevOperator_derivative_comp (q : ℕ) (t : K) (i : Fin 4) :
    (derivativeOperator P q i).comp (sobolevOperator P A hA (q+1) t) =
      (sobolevOperator P A hA q t).comp (derivativeOperator P q i) +
      (sobolevOperator P (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit A hA (standardDirection i).1) q t).comp (truncateOperator P q) := by
  apply ContinuousLinearMap.ext
  intro u
  exact sobolevOperator_derivative P A hA q t i u

private theorem sobolevOperator_continuous_aux (q : ℕ) :
    ∀ (A : C(K, Space →ᵇ Space →L[ℝ] Space))
      (hA : ContDiff ℝ ∞ (translateCoefficientPath A)),
      Continuous (fun t => sobolevOperator P A hA q t) := by
  induction q with
  | zero =>
    intro A hA
    apply continuous_of_valueComposition P
    simp_rw [sobolevOperator_value_comp]
    exact (smoothCoefficient_operator_continuous P A hA).clm_comp_const (valueOperator P 0)
  | succ q ih =>
    intro A hA
    apply continuous_of_value_and_derivatives P q
    · simp_rw [sobolevOperator_value_comp]
      exact (smoothCoefficient_operator_continuous P A hA).clm_comp_const (valueOperator P (q+1))
    · intro i
      simp_rw [sobolevOperator_derivative_comp]
      exact ((ih A hA).clm_comp_const (derivativeOperator P q i)).add
        ((ih (orbitDerivativePath A (standardDirection i).1)
          (orbitDerivativePath_orbit A hA (standardDirection i).1)).clm_comp_const (truncateOperator P q))

theorem sobolevOperator_continuous (q : ℕ) :
    Continuous (fun t => sobolevOperator P A hA q t) :=
  sobolevOperator_continuous_aux P q A hA

end EulerCoefficientPath
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual packet matrix coefficients provide the complete coefficient
towers required by the all-order nonlinear correction construction. -/

noncomputable section

namespace EulerPacketCylinderField.MatrixCoefficient

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSobolevCoefficientPressure EulerCoefficientPath EulerLpCylinderRectangular
  EulerPacketPointJets

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {raw : Domain → Space →L[ℝ] Space}

def toCoefficientTower (A : MatrixCoefficient T raw) :
    EulerAllOrderCorrectionData.CoefficientTower P T where
  coefficient := smoothCoefficient P A.path A.orbit
  jet q t := coefficientJet P A.path A.orbit q t
  continuous q := sobolevOperator_continuous P A.path A.orbit q

@[simp] theorem toCoefficientTower_coefficient (A : MatrixCoefficient T raw)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    ((A.toCoefficientTower P).coefficient t).coefficient x = A.path t x.1 := rfl

theorem toCoefficientTower_raw (A : MatrixCoefficient T raw)
    (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    ((A.toCoefficientTower P).coefficient t).coefficient (x,(θ : AddCircle P)) =
      raw (t,(x,θ)) := (A.raw_eq t x θ).symm

theorem toCoefficientTower_operator (A : MatrixCoefficient T raw)
    (t : Icc (0 : ℝ) T) :
    ((A.toCoefficientTower P).coefficient t).operator = fullOperatorMap P (A.path t) :=
  smoothCoefficient_operator P A.path A.orbit t

theorem toCoefficientTower_operator_continuous (A : MatrixCoefficient T raw) :
    Continuous (fun t => ((A.toCoefficientTower P).coefficient t).operator) :=
  smoothCoefficient_operator_continuous P A.path A.orbit

theorem toCoefficientTower_sobolev_value (A : MatrixCoefficient T raw)
    (q : ℕ) (t : Icc (0 : ℝ) T) (u : SobolevSpace P q) :
    value P (coefficientSobolevOperator P ((A.toCoefficientTower P).jet q t) u) =
      fullOperatorMap P (A.path t) (value P u) := by
  rw [coefficientSobolevOperator_value]
  exact congrArg (fun L => L (value P u)) (toCoefficientTower_operator P A t)

end EulerPacketCylinderField.MatrixCoefficient
end
end EulerChunkUnit

section EulerChunkUnit

/-! Literal composition, scaling and spatial differentiation of the
actual matrix-coefficient witnesses. -/

noncomputable section

namespace EulerPacketCylinderField.MatrixCoefficient

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerBoundedFieldCalculus
  EulerPacketPointJets
open scoped ContDiff BoundedContinuousFunction

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

variable {T : ℝ} {a b : Domain → Space →L[ℝ] Space}

def comp (A : MatrixCoefficient T a) (B : MatrixCoefficient T b) :
    MatrixCoefficient T (fun z => (a z).comp (b z)) where
  path := pathCompositionMap A.path B.path
  orbit := by
    have he : translateCoefficientPath (pathCompositionMap A.path B.path) =
        fun v => pathCompositionMap (translateCoefficientPath A.path v) (translateCoefficientPath B.path v) := by
      funext v
      apply ContinuousMap.ext
      intro t
      apply BoundedContinuousFunction.ext
      intro x
      rfl
    rw [he]
    exact pathComposition_contDiff _ _ A.orbit B.orbit
  raw_eq t x θ := by rw [A.raw_eq,B.raw_eq]; rfl

def add (A : MatrixCoefficient T a) (B : MatrixCoefficient T b) :
    MatrixCoefficient T (a+b) where
  path := A.path+B.path
  orbit := by
    convert A.orbit.add B.orbit using 1
    funext v
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  raw_eq t x θ := by change a (t,(x,θ))+b (t,(x,θ)) = _; rw [A.raw_eq,B.raw_eq]; rfl

def smul (A : MatrixCoefficient T a) (c : ℝ) : MatrixCoefficient T (c • a) where
  path := c • A.path
  orbit := by
    convert A.orbit.const_smul c using 1
    funext v
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  raw_eq t x θ := by change c • a (t,(x,θ)) = _; rw [A.raw_eq]; rfl

def spatialDerivative (A : MatrixCoefficient T a) (v : Space) :
    MatrixCoefficient T (fun z => fderiv ℝ (fun x => a (z.1,(x,z.2.2))) z.2.1 v) where
  path := orbitDerivativePath A.path v
  orbit := orbitDerivativePath_orbit A.path A.orbit v
  raw_eq t x θ := by
    have he : (fun y : Space => a (t,(y,θ))) = (A.path t : Space → Space →L[ℝ] Space) :=
      funext (fun y => A.raw_eq t y θ)
    change fderiv ℝ (fun y : Space => a (t,(y,θ))) x v = orbitDerivativePath A.path v t x
    rw [he,orbitDerivativePath_apply A.path A.orbit]

@[simp] theorem comp_path_apply (A : MatrixCoefficient T a) (B : MatrixCoefficient T b)
    (t : Icc (0 : ℝ) T) (x : Space) : (A.comp B).path t x = (A.path t x).comp (B.path t x) := rfl

@[simp] theorem smul_path_apply (A : MatrixCoefficient T a) (c : ℝ)
    (t : Icc (0 : ℝ) T) (x : Space) : (A.smul c).path t x = c • A.path t x := rfl

theorem spatialDerivative_path_apply (A : MatrixCoefficient T a) (v : Space)
    (t : Icc (0 : ℝ) T) (x : Space) :
    (A.spatialDerivative v).path t x = fderiv ℝ (A.path t : Space → Space →L[ℝ] Space) x v :=
  orbitDerivativePath_apply A.path A.orbit v t x

end EulerPacketCylinderField.MatrixCoefficient
end
end EulerChunkUnit

section EulerChunkUnit

/-! Bounded linear images of genuine uniformly smooth coefficient paths. -/

noncomputable section

namespace EulerMeanCoefficients.SmoothCoefficientPath

open ContinuousLinearMap EulerSmoothLimit
open scoped BoundedContinuousFunction ContDiff

variable {K V W : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Apply a fixed bounded linear map to the actual field and all its literal derivative jets. -/
def map (L : V →L[ℝ] W) (A : SmoothCoefficientPath K V) : SmoothCoefficientPath K W where
  field := mapCoefficientPath L A.field
  smooth t := L.contDiff.comp (A.smooth t)
  jet n := mapCoefficientPath (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin n => Space) V W L) (A.jet n)
  jet_eq n t x := by
    change L.compContinuousMultilinearMap (A.jet n t x) =
      iteratedFDeriv ℝ n (fun y : Space => L (A.field t y)) x
    rw [A.jet_eq]
    exact (L.iteratedFDeriv_comp_left ((A.smooth t).contDiffAt (x := x)) (i := n) ENat.LEInfty.out).symm

@[simp] theorem map_apply (L : V →L[ℝ] W) (A : SmoothCoefficientPath K V) (t : K) (x : Space) :
    (map L A).field t x = L (A.field t x) := rfl

/-- Contraction of coefficient values preserves every actual spatial derivative bound. -/
theorem map_derivative_bound (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) (A : SmoothCoefficientPath K V)
    (n : ℕ) (C : ℝ)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (A.field t : Space → V) x‖ ≤ C) (t : K) (x : Space) :
    ‖iteratedFDeriv ℝ n ((map L A).field t : Space → W) x‖ ≤ C := by
  have h := L.norm_iteratedFDeriv_comp_left ((A.smooth t).contDiffAt (x := x)) (n := n) ENat.LEInfty.out
  exact h.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (by simpa only [one_mul] using hb t x))

end EulerMeanCoefficients.SmoothCoefficientPath
end
end EulerChunkUnit


