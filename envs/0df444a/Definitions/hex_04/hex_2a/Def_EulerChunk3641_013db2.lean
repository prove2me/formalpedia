-- Prove2me | Definitions.hex_04.hex_2a.Def_EulerChunk3641_013db2
-- name    : EulerChunk3641_013db2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:40:24.63952+00:00
-- url     : https://prove2.me/theorems/042a3c06-1bd6-52e6-8d00-333e2a072259
-- title:
--   EulerChunk3641_013db2
-- statement:
--   EulerChunk3641_013db2 is a continuation chunk in the Euler mean-packet development, following the published chunk 013da2. It gives source coefficient bounds for the actual pressure path, with the same proofs as the staged 013db development repointed to the published 013da2 predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/euler/013db2/chunk_013db2.lean (gate run192).

import Definitions.hex_12.hex_a6.Def_EulerChunk3641_013da2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

section EulerChunkUnit

/-!
# Source coefficient bounds for the actual pressure path

The normal inverse is constructed from m, and the angular primitive is the
actual bounded scalar cylinder operator. The resulting fixed-Hq estimate
uses one fixed external radius and adds no shift to its supplied inputs.
-/

noncomputable section

namespace EulerSourceNormalResidualBounds

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerMeanCoefficients
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerSourceNormalCoefficient
  EulerCylinderScalarPrimitive EulerParameterWordGevrey EulerGevrey EulerTimeLpGramGevrey
  EulerTransverseForwardCoefficientGevrey EulerOperatorGevreyCalculus
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K ι : Type*} [TopologicalSpace K] [CompactSpace K] [Fintype ι]
  (M : SmoothCoefficientPath K (Space →L[ℝ] Space)) (m : SmoothCoefficientPath K Space)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖^2)
  (f v : C(K,CylinderL2 P Space))

def sourceResidual : C(K,CylinderL2 P ℝ) :=
  normalResidualPath P (normalFunctional m cm hcm hm) M.field f v

def sourcePressure : C(K,CylinderL2 P ℝ) :=
  pathPrimitive P (sourceResidual P M m cm hcm hm f v)

theorem sourceResidual_contDiff
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))
    (hv : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a v)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (sourceResidual P M m cm hcm hm f v)) :=
  normalResidualPath_contDiff P (normalFunctional m cm hcm hm) M.field f v
    (normalFunctional_translation_contDiff m cm hcm hm) M.translation_contDiff hf hv

theorem sourcePressure_contDiff
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))
    (hv : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a v)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (sourcePressure P M m cm hcm hm f v)) :=
  pathPrimitive_orbit_contDiff P _ (sourceResidual_contDiff P M m cm hcm hm f v hf hv)

/-- An explicit fixed-order coefficient polynomial for the pressure source. -/
def pressureCost (ι : Type*) [Fintype ι] (q : ℕ) (Ri Cm CM Df Dv : ℝ) : ℝ :=
  3*sobolevCoefficientAmplitude ι q (4*Ri) (3*Ri*Cm)*
    (Df+6*sobolevCoefficientAmplitude ι q (4*Ri) CM*Dv)

theorem sourceResidual_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))
    (hv : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a v))
    (Rc Cm CM Ri R Df Dv : ℝ) (hRc : 0 ≤ Rc) (hCm : 0 ≤ Cm) (hCM : 0 ≤ CM)
    (hDf : 0 ≤ Df) (hDv : 0 ≤ Dv) (hRi : 2*gramCost cm Cm 1*(Rc+1) ≤ Ri)
    (hR : sobolevCoefficientRadius ι (4*Ri) ≤ R)
    (hbm : ∀ n t x, ‖iteratedFDeriv ℝ n (m.field t : Space → Space) x‖ ≤ Cm*majorant Rc 0 n)
    (hbM : ∀ n t x, ‖iteratedFDeriv ℝ n (M.field t : Space → Space →L[ℝ] Space) x‖ ≤ CM*majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n, block directions q (fun a : LiftTangent => pathTranslate P a f) n 0 ≤ Df*majorant R d n)
    (hbv : ∀ n, block directions q (fun a : LiftTangent => pathTranslate P a v) n 0 ≤ Dv*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (sourceResidual P M m cm hcm hm f v)) n 0 ≤
      pressureCost ι q Ri Cm CM Df Dv*majorant R d n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds cm Cm Rc Ri hcm hRc hRi
  have hMr (j : ℕ) (a : Space) :
      ‖iteratedFDeriv ℝ j (translateCoefficientPath M.field) a‖ ≤ CM*majorant (4*Ri) 0 j :=
    (M.norm_iteratedFDeriv_translation_le j _ (mul_nonneg hCM (majorant_nonneg Rc hRc 0 j)) (hbM j) a).trans
      (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hCM)
  exact normalResidualPath_block_bound P (normalFunctional m cm hcm hm) M.field f v directions hd q
    (normalFunctional_translation_contDiff m cm hcm hm) M.translation_contDiff hf hv
    (4*Ri) (3*Ri*Cm) CM R Df Dv (by positivity) (by positivity) hCM hDf hDv hR
    (normalFunctional_translation_bound m cm hcm hm Rc Cm Ri hRc hCm hRi hbm) hMr d hbf hbv n

/-- The actual normalized angular pressure costs only the period, and preserves
the supplied fixed-order block, external radius, and shift. -/
theorem sourcePressure_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))
    (hv : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a v))
    (Rc Cm CM Ri R Df Dv : ℝ) (hRc : 0 ≤ Rc) (hCm : 0 ≤ Cm) (hCM : 0 ≤ CM)
    (hDf : 0 ≤ Df) (hDv : 0 ≤ Dv) (hRi : 2*gramCost cm Cm 1*(Rc+1) ≤ Ri)
    (hR : sobolevCoefficientRadius ι (4*Ri) ≤ R)
    (hbm : ∀ n t x, ‖iteratedFDeriv ℝ n (m.field t : Space → Space) x‖ ≤ Cm*majorant Rc 0 n)
    (hbM : ∀ n t x, ‖iteratedFDeriv ℝ n (M.field t : Space → Space →L[ℝ] Space) x‖ ≤ CM*majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n, block directions q (fun a : LiftTangent => pathTranslate P a f) n 0 ≤ Df*majorant R d n)
    (hbv : ∀ n, block directions q (fun a : LiftTangent => pathTranslate P a v) n 0 ≤ Dv*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (sourcePressure P M m cm hcm hm f v)) n 0 ≤
      (P*pressureCost ι q Ri Cm CM Df Dv)*majorant R d n := by
  have hr := sourceResidual_block_bound P M m cm hcm hm f v directions hd q hf hv
    Rc Cm CM Ri R Df Dv hRc hCm hCM hDf hDv hRi hR hbm hbM d hbf hbv n
  have hp := pathPrimitive_block_le P directions q (sourceResidual P M m cm hcm hm f v)
    (sourceResidual_contDiff P M m cm hcm hm f v hf hv) n 0
  exact hp.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hr (le_of_lt (Fact.out : 0 < P)))

end EulerSourceNormalResidualBounds
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual forced transverse history on packet fields

The forcing is an ordinary admissible cylinder path. Source deformation and
Hessian data construct its zero-endpoint history, physical velocity, true
time derivative, and scalar pressure path. No output regularity or equation
is included in the input.
-/

noncomputable section

namespace EulerTransversePacketProvider.HistoryData

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths EulerTimeLp
  EulerCylinderSmoothOrbit EulerCylinderAngleAverage EulerVolterraConvolution EulerMetricTransport
  EulerSourceNormalResidualBounds EulerPacketProfileRecursion EulerCylinderFieldReflection
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) {raw : VectorField} (G : Forcing P D raw)

abbrev forcingPath := includePath P D.support D.support_measurable G.path

def coordinatePath : C(Icc (0 : ℝ) D.T,CylinderL2 P U) :=
  B.coefficients.velocityPath P (pathLp D.T D.T_pos.le (forcingPath G))

def coordinateDerivativePath : C(Icc (0 : ℝ) D.T,CylinderL2 P U) :=
  B.coefficients.accelerationPath P (forcingPath G)

def velocityPath : C(Icc (0 : ℝ) D.T,CylinderL2 P Space) :=
  B.coefficients.physicalVelocity P (forcingPath G)

def derivativePath : C(Icc (0 : ℝ) D.T,CylinderL2 P Space) :=
  B.coefficients.physicalDerivative P (forcingPath G)

def pressurePath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ) :=
  sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    (forcingPath G) (B.velocityPath G)

theorem coordinatePath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (B.coordinatePath G)) :=
  B.coefficients.velocityPath_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff (forcingPath G) G.path_orbit

theorem coordinateDerivativePath_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (B.coordinateDerivativePath G)) :=
  B.coefficients.accelerationPath_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff (forcingPath G) G.path_orbit

theorem velocityPath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (B.velocityPath G)) :=
  B.coefficients.physicalVelocity_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff (forcingPath G) G.path_orbit

theorem derivativePath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (B.derivativePath G)) :=
  B.coefficients.physicalDerivative_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff (forcingPath G) G.path_orbit

theorem pressurePath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (B.pressurePath G)) :=
  sourcePressure_contDiff P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    (forcingPath G) (B.velocityPath G) G.path_orbit (B.velocityPath_orbit G)

theorem coordinatePath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (B.coordinatePath G))
      (B.coordinateDerivativePath G t) (Icc (0 : ℝ) D.T) t :=
  B.coefficients.velocity_hasDerivWithinAt P (forcingPath G) t

theorem velocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (B.velocityPath G))
      (B.derivativePath G t) (Icc (0 : ℝ) D.T) t :=
  B.coefficients.physicalVelocity_hasDerivWithinAt P (forcingPath G) t

theorem coordinatePath_supported (t : Icc (0 : ℝ) D.T) :
    B.coordinatePath G t ∈ Supported P U D.support D.support_measurable :=
  B.coefficients.velocityPath_supported P D.support D.support_measurable
    (forcingPath G) (fun s => (G.path s).property) t

theorem velocityPath_supported (t : Icc (0 : ℝ) D.T) :
    B.velocityPath G t ∈ Supported P Space D.support D.support_measurable :=
  B.coefficients.physicalVelocity_supported P D.support D.support_measurable
    (forcingPath G) (fun s => (G.path s).property) t

theorem derivativePath_supported (t : Icc (0 : ℝ) D.T) :
    B.derivativePath G t ∈ Supported P Space D.support D.support_measurable :=
  B.coefficients.physicalDerivative_supported P D.support D.support_measurable
    (forcingPath G) (fun s => (G.path s).property) t

theorem coordinatePath_mean_zero (t : Icc (0 : ℝ) D.T) : average P (B.coordinatePath G t) = 0 :=
  B.coefficients.velocityPath_mean_zero P (forcingPath G) G.mean_zero t

theorem velocityPath_mean_zero (t : Icc (0 : ℝ) D.T) : average P (B.velocityPath G t) = 0 :=
  B.coefficients.physicalVelocity_mean_zero P (forcingPath G) G.mean_zero t

theorem derivativePath_mean_zero (t : Icc (0 : ℝ) D.T) : average P (B.derivativePath G t) = 0 :=
  B.coefficients.physicalDerivative_mean_zero P (forcingPath G) G.mean_zero t

def field (t : Icc (0 : ℝ) D.T) : LiftDomain P → Space :=
  pointField P (B.velocityPath G) (B.velocityPath_orbit G) t

def derivativeField (t : Icc (0 : ℝ) D.T) : LiftDomain P → Space :=
  pointField P (B.derivativePath G) (B.derivativePath_orbit G) t

theorem field_smooth (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (B.field G t) x) :=
  pointField_smooth P (B.velocityPath G) (B.velocityPath_orbit G) t x

theorem derivativeField_smooth (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (B.derivativeField G t) x) :=
  pointField_smooth P (B.derivativePath G) (B.derivativePath_orbit G) t x

theorem field_ae (t : Icc (0 : ℝ) D.T) :
    B.velocityPath G t =ᵐ[liftMeasure P] B.field G t :=
  pointField_ae P (B.velocityPath G) (B.velocityPath_orbit G) t

theorem derivativeField_ae (t : Icc (0 : ℝ) D.T) :
    B.derivativePath G t =ᵐ[liftMeasure P] B.derivativeField G t :=
  pointField_ae P (B.derivativePath G) (B.derivativePath_orbit G) t

theorem field_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    HasDerivWithinAt (fun s => B.field G (D.clamp s) x)
      (B.derivativeField G t x) (Icc (0 : ℝ) D.T) t :=
  pointField_hasDerivWithinAt P D.T D.T_pos.le (B.velocityPath G) (B.derivativePath G)
    (B.velocityPath_orbit G) (B.derivativePath_orbit G) (B.velocityPath_time G) t x

theorem field_zero_outside (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) (hx : x.1 ∉ D.support) :
    B.field G t x = 0 := by
  change pointField P (B.velocityPath G) (B.velocityPath_orbit G) t x = 0
  rw [pointField_eq_representative]
  exact representative_zero_outside P D.support D.support_measurable D.support_compact.isClosed
    _ _ (B.velocityPath_supported G t) x hx

theorem derivativeField_zero_outside (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) (hx : x.1 ∉ D.support) :
    B.derivativeField G t x = 0 := by
  change pointField P (B.derivativePath G) (B.derivativePath_orbit G) t x = 0
  rw [pointField_eq_representative]
  exact representative_zero_outside P D.support D.support_measurable D.support_compact.isClosed
    _ _ (B.derivativePath_supported G t) x hx

omit [CompleteSpace U] in
theorem normal_ne_zero (t : Icc (0 : ℝ) D.T) (x : Space) : D.normal.field t x ≠ 0 := by
  intro hzero
  have hb := D.normal_lower t x
  rw [hzero,norm_zero,zero_pow (by omega : 2 ≠ 0)] at hb
  exact (not_le_of_gt D.normalLower_pos) hb

theorem balance_ae (t : Icc (0 : ℝ) D.T) :
    ∀ᵐ x ∂liftMeasure P,
      B.derivativePath G t x+D.M.field t x.1 (B.velocityPath G t x)+
        ((⟪D.normal.field t x.1,forcingPath G t x⟫_ℝ-
          2*⟪D.normal.field t x.1,D.M.field t x.1 (B.velocityPath G t x)⟫_ℝ)/
          ‖D.normal.field t x.1‖^2) • D.normal.field t x.1 = forcingPath G t x :=
  B.coefficients.physical_balance_ae P (forcingPath G)
    (fun t x => D.M.field t x) (fun t x => D.normal.field t x)
    (normal_ne_zero (D := D)) D.frame_tangent D.frame_range D.frame_strain t

theorem field_tangent (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ⟪D.normal.field t x.1,B.field G t x⟫_ℝ = 0 := by
  have hae : (fun y : LiftDomain P => ⟪D.normal.field t y.1,B.field G t y⟫_ℝ) =ᵐ[liftMeasure P]
      (fun _ => 0) := by
    filter_upwards [B.coefficients.physicalVelocity_ae P (forcingPath G) t,B.field_ae G t] with y hq ha
    change B.velocityPath G t y = D.frame.field t y.1 (B.coordinatePath G t y) at hq
    rw [← ha,hq]
    exact D.frame_tangent t y.1 _
  exact congrFun (Measure.eq_of_ae_eq hae
    (((D.normal.field t).continuous.comp continuous_fst).inner
      (smoothField_continuous P _ (B.field_smooth G t))) continuous_const) x

end EulerTransversePacketProvider.HistoryData
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Quantitative operator algebra for the actual fixed-space endpoint solve.
The input called `R` below is an inverse operator; the transverse specialization
constructs it by coercivity and discharges all of its norm bounds.
-/

noncomputable section


namespace EulerCoerciveEndpointBounds

open ContinuousLinearMap

variable {S E V F G W : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_comp_sub_le (A B : F →L[ℝ] G) (C D : W →L[ℝ] F) :
    ‖A.comp C - B.comp D‖ ≤ ‖A - B‖ * ‖C‖ + ‖B‖ * ‖C - D‖ := by
  have he : A.comp C - B.comp D = (A - B).comp C + B.comp (C - D) := by
    ext x
    simp only [comp_apply, sub_apply, add_apply, map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _))

/-- The actual algebraic stationary correction in a fixed coordinate space. -/
def correctionOperator (D : S →L[ℝ] E) (R : S →L[ℝ] S) (A : E →L[ℝ] E) : E →L[ℝ] E :=
  D.comp (R.comp (D.adjoint.comp A))

def endpointOperator (D : S →L[ℝ] E) (R : S →L[ℝ] S) (A : E →L[ℝ] E)
    (L : V →L[ℝ] E) : V →L[ℝ] E := L - (correctionOperator D R A).comp L

theorem correctionOperator_norm_le (D : S →L[ℝ] E) (R : S →L[ℝ] S) (A : E →L[ℝ] E)
    (d r a : ℝ) (hd : ‖D‖ ≤ d) (hr : ‖R‖ ≤ r) (ha : ‖A‖ ≤ a) :
    ‖correctionOperator D R A‖ ≤ d ^ 2 * r * a := by
  have hd0 := (norm_nonneg D).trans hd
  have hr0 := (norm_nonneg R).trans hr
  have ha0 := (norm_nonneg A).trans ha
  have hDA : ‖D.adjoint.comp A‖ ≤ d * a := by
    apply (opNorm_comp_le _ _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul hd ha (norm_nonneg _) hd0
  have hRDA : ‖R.comp (D.adjoint.comp A)‖ ≤ r * (d * a) :=
    (opNorm_comp_le _ _).trans (mul_le_mul hr hDA (norm_nonneg _) hr0)
  exact ((opNorm_comp_le _ _).trans
    (mul_le_mul hd hRDA (norm_nonneg _) hd0)).trans_eq (by ring)

theorem correctionOperator_sub_norm_le
    (D D' : S →L[ℝ] E) (R R' : S →L[ℝ] S) (A A' : E →L[ℝ] E)
    (d r a δd δr δa : ℝ)
    (hd : ‖D‖ ≤ d) (hd' : ‖D'‖ ≤ d) (hr : ‖R‖ ≤ r) (hr' : ‖R'‖ ≤ r)
    (ha : ‖A‖ ≤ a) (_ha' : ‖A'‖ ≤ a)
    (hδd : ‖D - D'‖ ≤ δd) (hδr : ‖R - R'‖ ≤ δr) (hδa : ‖A - A'‖ ≤ δa) :
    ‖correctionOperator D R A - correctionOperator D' R' A'‖ ≤
      2 * d * r * a * δd + d ^ 2 * a * δr + d ^ 2 * r * δa := by
  have hd0 := (norm_nonneg D).trans hd
  have hr0 := (norm_nonneg R).trans hr
  have ha0 := (norm_nonneg A).trans ha
  have hδd0 := (norm_nonneg (D-D')).trans hδd
  have hδr0 := (norm_nonneg (R-R')).trans hδr
  have hδa0 := (norm_nonneg (A-A')).trans hδa
  have hDA : ‖D.adjoint.comp A‖ ≤ d * a := by
    apply (opNorm_comp_le _ _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul hd ha (norm_nonneg _) hd0
  have hDAδ : ‖D.adjoint.comp A - D'.adjoint.comp A'‖ ≤ δd * a + d * δa := by
    apply (norm_comp_sub_le _ _ _ _).trans
    have hh : ‖D.adjoint - D'.adjoint‖ = ‖D-D'‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rw [hh, LinearIsometryEquiv.norm_map]
    exact add_le_add (mul_le_mul hδd ha (norm_nonneg _) hδd0)
      (mul_le_mul hd' hδa (norm_nonneg _) hd0)
  have hRDA : ‖R.comp (D.adjoint.comp A)‖ ≤ r * (d * a) :=
    (opNorm_comp_le _ _).trans (mul_le_mul hr hDA (norm_nonneg _) hr0)
  have hRDAδ : ‖R.comp (D.adjoint.comp A) - R'.comp (D'.adjoint.comp A')‖ ≤
      δr * (d * a) + r * (δd * a + d * δa) := by
    apply (norm_comp_sub_le _ _ _ _).trans
    exact add_le_add (mul_le_mul hδr hDA (norm_nonneg _) hδr0)
      (mul_le_mul hr' hDAδ (norm_nonneg _) hr0)
  apply ((norm_comp_sub_le _ _ _ _).trans
    (add_le_add (mul_le_mul hδd hRDA (norm_nonneg _) hδd0)
      (mul_le_mul hd' hRDAδ (norm_nonneg _) hd0))).trans_eq
  ring

theorem endpointOperator_norm_le (D : S →L[ℝ] E) (R : S →L[ℝ] S) (A : E →L[ℝ] E)
    (L : V →L[ℝ] E) (d r a l : ℝ)
    (hd : ‖D‖ ≤ d) (hr : ‖R‖ ≤ r) (ha : ‖A‖ ≤ a) (hl : ‖L‖ ≤ l) :
    ‖endpointOperator D R A L‖ ≤ (1 + d ^ 2 * r * a) * l := by
  have hs := correctionOperator_norm_le D R A d r a hd hr ha
  have hs0 := (norm_nonneg _).trans hs
  apply ((norm_sub_le _ _).trans (add_le_add hl ((opNorm_comp_le _ _).trans
    (mul_le_mul hs hl (norm_nonneg _) hs0)))).trans_eq
  ring

theorem endpointOperator_sub_norm_le
    (D D' : S →L[ℝ] E) (R R' : S →L[ℝ] S) (A A' : E →L[ℝ] E)
    (L L' : V →L[ℝ] E) (d r a l δd δr δa δl : ℝ)
    (hd : ‖D‖ ≤ d) (hd' : ‖D'‖ ≤ d) (hr : ‖R‖ ≤ r) (hr' : ‖R'‖ ≤ r)
    (ha : ‖A‖ ≤ a) (ha' : ‖A'‖ ≤ a) (hl : ‖L‖ ≤ l)
    (hδd : ‖D - D'‖ ≤ δd) (hδr : ‖R - R'‖ ≤ δr)
    (hδa : ‖A - A'‖ ≤ δa) (hδl : ‖L - L'‖ ≤ δl) :
    ‖endpointOperator D R A L - endpointOperator D' R' A' L'‖ ≤
      (1 + d ^ 2 * r * a) * δl +
        (2 * d * r * a * δd + d ^ 2 * a * δr + d ^ 2 * r * δa) * l := by
  have hs := correctionOperator_norm_le D' R' A' d r a hd' hr' ha'
  have hs0 := (norm_nonneg _).trans hs
  have hds := correctionOperator_sub_norm_le D D' R R' A A' d r a δd δr δa
    hd hd' hr hr' ha ha' hδd hδr hδa
  have hds0 := (norm_nonneg _).trans hds
  have hprod := (norm_comp_sub_le (correctionOperator D R A)
    (correctionOperator D' R' A') L L').trans
      (add_le_add (mul_le_mul hds hl (norm_nonneg _) hds0)
        (mul_le_mul hs hδl (norm_nonneg _) hs0))
  have he : endpointOperator D R A L - endpointOperator D' R' A' L' =
      (L-L') - ((correctionOperator D R A).comp L - (correctionOperator D' R' A').comp L') := by
    unfold endpointOperator
    abel
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add hδl hprod)).trans_eq (by ring)

/-- The transported quadratic form used by the fixed-coordinate inverse. -/
def formOperator (D : S →L[ℝ] E) (A : E →L[ℝ] E) : S →L[ℝ] S :=
  D.adjoint.comp (A.comp D)

theorem formOperator_sub_norm_le
    (D D' : S →L[ℝ] E) (A A' : E →L[ℝ] E) (d a δd δa : ℝ)
    (hd : ‖D‖ ≤ d) (hd' : ‖D'‖ ≤ d) (ha : ‖A‖ ≤ a) (ha' : ‖A'‖ ≤ a)
    (hδd : ‖D-D'‖ ≤ δd) (hδa : ‖A-A'‖ ≤ δa) :
    ‖formOperator D A - formOperator D' A'‖ ≤ 2 * d * a * δd + d ^ 2 * δa := by
  have had : ‖D.adjoint-D'.adjoint‖ ≤ δd := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hδd
  have h := correctionOperator_sub_norm_le D.adjoint D'.adjoint A A'
    (ContinuousLinearMap.id ℝ S) (ContinuousLinearMap.id ℝ S) d a 1 δd δa 0
    (by simpa only [LinearIsometryEquiv.norm_map] using hd)
    (by simpa only [LinearIsometryEquiv.norm_map] using hd') ha ha' norm_id_le norm_id_le
    had hδa (by simp)
  simpa only [correctionOperator, adjoint_adjoint, comp_id, mul_one, mul_zero, add_zero,
    formOperator] using h

end EulerCoerciveEndpointBounds
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The initial-zero primitive of an actual Bochner L² time field.  In contrast to
the terminal-zero primitive, this applies to the nonzero-terminal paths used
in the activation argument.  The factor `T²/2` is proved from integration.
-/

noncomputable section

namespace EulerInitialTimePrimitive

open MeasureTheory Set EulerTimeLp EulerTerminalTimePrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual real-time primitive, normalized at the initial endpoint. -/
def initialRealPrimitive (T : ℝ) (u : TimeLp T E) (t : ℝ) : E :=
  realPrimitive T u t - realPrimitive T u 0

theorem initialRealPrimitive_eq_integral (T : ℝ) (u : TimeLp T E) (t : ℝ) :
    initialRealPrimitive T u t = ∫ s in 0..t, zeroExtension T u s :=
  realPrimitive_increment T u 0 t

@[simp] theorem initialRealPrimitive_initial (T : ℝ) (u : TimeLp T E) :
    initialRealPrimitive T u 0 = 0 := sub_self _

theorem initialRealPrimitive_continuous (T : ℝ) (u : TimeLp T E) :
    Continuous (initialRealPrimitive T u) :=
  (realPrimitive_continuous T u).sub continuous_const

theorem initialRealPrimitive_absolutelyContinuous (T : ℝ) (u : TimeLp T E) :
    AbsolutelyContinuousOnInterval (initialRealPrimitive T u) 0 T :=
  (realPrimitive_absolutelyContinuous T u).sub
    ((LipschitzWith.const (realPrimitive T u 0)).lipschitzOnWith.absolutelyContinuousOnInterval)

theorem initialRealPrimitive_hasDerivAt_ae [CompleteSpace E] (T : ℝ)
    (u : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (initialRealPrimitive T u) (u t) t := by
  filter_upwards [realPrimitive_hasDerivAt_ae T u] with t ht
  exact ht.sub_const _

/-- The sharp pointwise initial trace estimate. -/
theorem initialRealPrimitive_norm_sq_le (T : ℝ) (u : TimeLp T E) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖initialRealPrimitive T u t‖ ^ 2 ≤ t * ‖u‖ ^ 2 := by
  have hlocal := norm_integral_sq_le_length_mul (zeroExtension T u) ht.1
    (zeroExtension_integrable T u).intervalIntegrable
    (zeroExtension_norm_sq_integrable T u).intervalIntegrable
  have hmono : (∫ s in 0..t, ‖zeroExtension T u s‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact (setIntegral_le_integral (zeroExtension_norm_sq_integrable T u)
      (Filter.Eventually.of_forall (fun s => sq_nonneg ‖zeroExtension T u s‖))).trans_eq
      (zeroExtension_norm_sq_integral T u)
  rw [initialRealPrimitive_eq_integral]
  simpa only [sub_zero] using hlocal.trans
    (mul_le_mul_of_nonneg_left hmono (by simpa only [sub_zero] using ht.1))

theorem initialRealPrimitive_norm_le (T : ℝ) (u : TimeLp T E) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖initialRealPrimitive T u t‖ ≤ Real.sqrt t * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt ht.1]
  exact initialRealPrimitive_norm_sq_le T u t ht

def initialPath (T : ℝ) (u : TimeLp T E) : C(Icc (0 : ℝ) T, E) :=
  ⟨fun t => initialRealPrimitive T u t,
    (initialRealPrimitive_continuous T u).comp continuous_subtype_val⟩

theorem initialPath_add (T : ℝ) (hT : 0 ≤ T) (u v : TimeLp T E) :
    initialPath T (u + v) = initialPath T u + initialPath T v := by
  ext t
  change primitivePath T (u + v) t - primitivePath T (u + v) ⟨0, le_rfl, hT⟩ =
    (primitivePath T u t - primitivePath T u ⟨0, le_rfl, hT⟩) +
      (primitivePath T v t - primitivePath T v ⟨0, le_rfl, hT⟩)
  rw [primitivePath_add]
  simp only [ContinuousMap.add_apply]
  abel

theorem initialPath_smul (T : ℝ) (hT : 0 ≤ T) (a : ℝ) (u : TimeLp T E) :
    initialPath T (a • u) = a • initialPath T u := by
  ext t
  change primitivePath T (a • u) t - primitivePath T (a • u) ⟨0, le_rfl, hT⟩ =
    a • (primitivePath T u t - primitivePath T u ⟨0, le_rfl, hT⟩)
  rw [primitivePath_smul]
  simp only [ContinuousMap.smul_apply, smul_sub]

theorem initialPath_norm_le (T : ℝ) (_hT : 0 ≤ T) (u : TimeLp T E) :
    ‖initialPath T u‖ ≤ Real.sqrt T * ‖u‖ := by
  apply (ContinuousMap.norm_le _
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
  intro t
  exact (initialRealPrimitive_norm_le T u t t.property).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt t.property.2) (norm_nonneg _))

/-- Bounded initial integration of genuine L² data. -/
def initialPrimitive (T : ℝ) (hT : 0 ≤ T) :
    TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  ({ toFun := initialPath T
     map_add' := initialPath_add T hT
     map_smul' := fun a u => by
       simpa only [RingHom.id_apply] using initialPath_smul T hT a u } :
      TimeLp T E →ₗ[ℝ] C(Icc (0 : ℝ) T, E)).mkContinuous
    (Real.sqrt T) (initialPath_norm_le T hT)

@[simp] theorem initialPrimitive_apply (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E)
    (t : Icc (0 : ℝ) T) :
    initialPrimitive T hT u t = initialRealPrimitive T u t := rfl

@[simp] theorem initialPrimitive_initial (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    initialPrimitive T hT u ⟨0, le_rfl, hT⟩ = 0 :=
  initialRealPrimitive_initial T u

theorem initialPrimitive_eq_terminal_sub (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E)
    (t : Icc (0 : ℝ) T) :
    initialPrimitive T hT u t = terminalPrimitive T hT u t - initialTrace T hT u := rfl

def initialPrimitiveTimeLp (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] TimeLp T E :=
  (pathLpOperator T hT).comp (initialPrimitive T hT)

theorem initialPrimitiveTimeLp_ae (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    (initialPrimitiveTimeLp T hT u : ℝ → E) =ᵐ[timeMeasure T]
      initialRealPrimitive T u := by
  change (pathLp T hT (initialPrimitive T hT u) : ℝ → E) =ᵐ[timeMeasure T] _
  filter_upwards [pathLp_ae T hT (initialPrimitive T hT u),
    ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [ht]
  change initialRealPrimitive T u (projIcc 0 T hT t) = initialRealPrimitive T u t
  rw [projIcc_of_mem hT hmem]

/-- The sharp initial-zero Poincaré estimate is independent of the terminal value. -/
theorem initialPrimitive_poincare (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    (∫ t in 0..T, ‖initialRealPrimitive T u t‖ ^ 2) ≤ T ^ 2 / 2 * ‖u‖ ^ 2 := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT
    (((initialRealPrimitive_continuous T u).norm.pow 2).intervalIntegrable 0 T)
    ((continuous_id.mul continuous_const).intervalIntegrable (a := 0) (b := T))
    (fun t ht => initialRealPrimitive_norm_sq_le T u t ht)
  have he : (∫ t in 0..T, t * ‖u‖ ^ 2) = T ^ 2 / 2 * ‖u‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num
  exact hi.trans_eq he

theorem initialPrimitiveTimeLp_norm_sq_le (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    ‖initialPrimitiveTimeLp T hT u‖ ^ 2 ≤ T ^ 2 / 2 * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  have he : (∫ t, ‖(initialPrimitiveTimeLp T hT u : ℝ → E) t‖ ^ 2 ∂timeMeasure T) =
      ∫ t in 0..T, ‖initialRealPrimitive T u t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae ((initialPrimitiveTimeLp_ae T hT u).mono
      (fun _ h => congrArg (fun v : E => ‖v‖ ^ 2) h))
  rw [he]
  exact initialPrimitive_poincare T hT u

end EulerInitialTimePrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Initial-zero versions of the actual H¹ product and reconstruction lemmas.
These permit nonzero terminal values and hence explicit affine coordinate
lifts in the fixed-space endpoint problem.
-/

noncomputable section

namespace EulerInitialTimePrimitive

open MeasureTheory Set ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct EulerTimeH1FieldProduct
  EulerTimeWeakDerivative

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem eq_initialRealPrimitive_of_ac_hasDerivAt_ae
    (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) (η : ℝ → E)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (u t) t)
    (hzero : η 0 = 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    η t = initialRealPrimitive T u t := by
  have hd : ∀ᵐ s ∂timeMeasure T, HasDerivAt (fun r => η r - η T) (u s) s := by
    filter_upwards [hder] with s hs
    exact hs.sub_const _
  have he := eq_realPrimitive_of_ac_hasDerivAt_ae T hT u (fun r => η r - η T)
    (hη.sub ((LipschitzWith.const (η T)).lipschitzOnWith.absolutelyContinuousOnInterval))
    hd (sub_self _)
  have h₀ := he 0 ⟨le_rfl, hT⟩
  change η t = realPrimitive T u t - realPrimitive T u 0
  rw [← he t ht, ← h₀, hzero]
  abel

omit [CompleteSpace E] in
theorem initialPrimitiveTimeLp_eq_primitive_of_trace_zero
    (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) (hu : initialTrace T hT u = 0) :
    initialPrimitiveTimeLp T hT u = primitiveTimeLp T hT u := by
  have h₀ : realPrimitive T u 0 = 0 := hu
  apply Lp.ext
  filter_upwards [initialPrimitiveTimeLp_ae T hT u, primitiveTimeLp_ae T hT u]
    with t hi ht
  rw [hi, ht, initialRealPrimitive, h₀, sub_zero]

variable (T : ℝ) (hT : 0 ≤ T) (A A₁ : C(Icc (0 : ℝ) T, E →L[ℝ] F))

def initialProductDerivative : TimeLp T E →L[ℝ] TimeLp T F :=
  (timeMultiplier T hT A₁).comp (initialPrimitiveTimeLp T hT) + timeMultiplier T hT A

def initialProductPrimitive (u : TimeLp T E) (t : ℝ) : F :=
  extendPath T hT A t (initialRealPrimitive T u t)

omit [CompleteSpace E] [CompleteSpace F] in
theorem initialProductDerivative_ae (u : TimeLp T E) :
    (initialProductDerivative T hT A A₁ u : ℝ → F) =ᵐ[timeMeasure T]
      fun t => extendPath T hT A₁ t (initialRealPrimitive T u t) + extendPath T hT A t (u t) := by
  filter_upwards [fieldProductDerivative_ae T hT A A₁ (initialPrimitiveTimeLp T hT u) u,
    initialPrimitiveTimeLp_ae T hT u] with t hd hu
  change fieldProductDerivative T hT A A₁ (initialPrimitiveTimeLp T hT u) u t = _
  rw [hd, hu]

variable (hd : ∀ t : Icc (0 : ℝ) T,
  HasDerivWithinAt (extendPath T hT A) (A₁ t) (Icc (0 : ℝ) T) t)

include hd in
omit [CompleteSpace E] [CompleteSpace F] in
theorem initialProductPrimitive_absolutelyContinuous (u : TimeLp T E) :
    AbsolutelyContinuousOnInterval (initialProductPrimitive T hT A u) 0 T :=
  clm_apply_absolutelyContinuous (operatorPath_absolutelyContinuous T hT A A₁ hd)
    (initialRealPrimitive_absolutelyContinuous T u)

include hd in
omit [CompleteSpace F] in
theorem initialProductPrimitive_hasDerivAt_ae (u : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (initialProductPrimitive T hT A u) (initialProductDerivative T hT A A₁ u t) t :=
  fieldProduct_hasDerivAt_ae T hT A A₁ hd (initialPrimitiveTimeLp T hT u) u
    (initialRealPrimitive T u) (initialPrimitiveTimeLp_ae T hT u)
    (initialRealPrimitive_hasDerivAt_ae T u)

include hd in
theorem initialPrimitive_initialProductDerivative (u : TimeLp T E) (t : Icc (0 : ℝ) T) :
    initialPrimitive T hT (initialProductDerivative T hT A A₁ u) t =
      A t (initialPrimitive T hT u t) := by
  have he := eq_initialRealPrimitive_of_ac_hasDerivAt_ae T hT
    (initialProductDerivative T hT A A₁ u) (initialProductPrimitive T hT A u)
    (initialProductPrimitive_absolutelyContinuous T hT A A₁ hd u)
    (initialProductPrimitive_hasDerivAt_ae T hT A A₁ hd u)
    (by simp only [initialProductPrimitive, initialRealPrimitive_initial, map_zero]) t t.property
  simpa only [initialProductPrimitive, extendPath, projIcc_of_mem hT t.property,
    initialPrimitive_apply] using he.symm

omit [CompleteSpace E] [CompleteSpace F] in
theorem initialProductDerivative_eq_product_of_trace_zero (u : TimeLp T E)
    (hu : initialTrace T hT u = 0) :
    initialProductDerivative T hT A A₁ u = productDerivative T hT A A₁ u := by
  change timeMultiplier T hT A₁ (initialPrimitiveTimeLp T hT u) + timeMultiplier T hT A u = _
  rw [initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT u hu]
  rfl

/-- Constants embedded as a genuine bounded operator into time L². -/
def constantFieldOperator : E →L[ℝ] TimeLp T E :=
  (pathLpOperator T hT).comp (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T))

omit [CompleteSpace E] in
theorem constantFieldOperator_ae (x : E) :
    (constantFieldOperator T hT x : ℝ → E) =ᵐ[timeMeasure T] fun _ => x :=
  pathLp_ae T hT (ContinuousMap.const (Icc (0 : ℝ) T) x)

theorem initialPrimitive_constantFieldOperator (x : E) (t : Icc (0 : ℝ) T) :
    initialPrimitive T hT (constantFieldOperator T hT x) t = (t : ℝ) • x := by
  have hlin : AbsolutelyContinuousOnInterval (fun s : ℝ => s • x) 0 T :=
    (toSpanSingleton ℝ x).lipschitz.lipschitzOnWith.absolutelyContinuousOnInterval
  apply Eq.symm
  apply eq_initialRealPrimitive_of_ac_hasDerivAt_ae T hT (constantFieldOperator T hT x)
    (fun s : ℝ => s • x) hlin _ (zero_smul ℝ x) t t.property
  filter_upwards [constantFieldOperator_ae T hT x] with s hs
  rw [hs]
  simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const x

end EulerInitialTimePrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The endpoint Schur complement of a coercive quadratic form.  The stationary
extension is constructed by the inverse of the form on the closed zero-trace
space.  No stationary extension or Dirichlet-to-Neumann map is an input.
-/

noncomputable section

namespace EulerDirichletEndpointReduction

open InnerProductSpace ContinuousLinearMap EulerCoerciveProjection

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

variable (S : Submodule ℝ E) [CompleteSpace S]
  (A : E →L[ℝ] E) (c : ℝ) (hc : 0 < c)
  (hA : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)

/-- The zero-trace correction obtained by a genuine coercive inverse. -/
def correction : E →L[ℝ] S :=
  (projectedInverse S A c hc hA).comp (S.orthogonalProjectionOnto.comp A)

/-- Subtract the solved zero-trace correction from any trial extension. -/
def stationaryPart : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - S.subtypeL.comp (correction S A c hc hA)

theorem stationaryPart_eq (x : E) :
    stationaryPart S A c hc hA x = x - (correction S A c hc hA x : E) := rfl

theorem correction_equation (x : E) (v : S) :
    ⟪A (correction S A c hc hA x : E), (v : E)⟫_ℝ = ⟪A x, (v : E)⟫_ℝ := by
  rw [← projectedOperator_inner S A]
  change ⟪projectedOperator S A
    (projectedInverse S A c hc hA (S.orthogonalProjectionOnto (A x))), v⟫_ℝ = _
  rw [projectedOperator_inverse_apply]
  exact S.inner_orthogonalProjectionOnto_eq_of_mem_right v (A x)

/-- The constructed extension satisfies all zero-trace stationary equations. -/
theorem stationaryPart_orthogonal (x : E) (v : S) :
    ⟪A (stationaryPart S A c hc hA x), (v : E)⟫_ℝ = 0 := by
  rw [stationaryPart_eq, map_sub, inner_sub_left, correction_equation, sub_self]

theorem stationaryPart_sub_mem (x : E) : stationaryPart S A c hc hA x - x ∈ S := by
  rw [stationaryPart_eq]
  have he : x - (correction S A c hc hA x : E) - x =
      -(correction S A c hc hA x : E) := by abel
  rw [he]
  exact S.neg_mem (correction S A c hc hA x).property

theorem stationaryPart_subspace (v : S) : stationaryPart S A c hc hA (v : E) = 0 := by
  have hcorr : correction S A c hc hA (v : E) = v := by
    change coerciveInverse (projectedOperator S A) c hc
      (projectedOperator_coercive S A c hA) (projectedOperator S A v) = v
    exact inverse_operator_apply _ _ _ _ v
  rw [stationaryPart_eq, hcorr, sub_self]

/-- The actual extension depends only on the terminal class of the trial. -/
theorem stationaryPart_eq_of_sub_mem (x y : E) (hxy : x - y ∈ S) :
    stationaryPart S A c hc hA x = stationaryPart S A c hc hA y := by
  have he := stationaryPart_subspace S A c hc hA ⟨x - y, hxy⟩
  change stationaryPart S A c hc hA (x - y) = 0 at he
  rw [map_sub] at he
  exact sub_eq_zero.mp he

/-- Energy splits orthogonally along the stationary extension and zero-trace variations. -/
theorem energy_split (hAs : A.IsSymmetric) (x : E) (v : S) :
    ⟪A (stationaryPart S A c hc hA x + (v : E)),
      stationaryPart S A c hc hA x + (v : E)⟫_ℝ =
        ⟪A (stationaryPart S A c hc hA x), stationaryPart S A c hc hA x⟫_ℝ +
          ⟪A (v : E), (v : E)⟫_ℝ := by
  have hz := stationaryPart_orthogonal S A c hc hA x v
  have hz' : ⟪A (v : E), stationaryPart S A c hc hA x⟫_ℝ = 0 := by
    have hs := hAs (v : E) (stationaryPart S A c hc hA x)
    change ⟪A (v : E), stationaryPart S A c hc hA x⟫_ℝ =
      ⟪(v : E), A (stationaryPart S A c hc hA x)⟫_ℝ at hs
    rw [hs, real_inner_comm]
    exact hz
  simp only [map_add, inner_add_left, inner_add_right, hz, hz', add_zero, zero_add]

/-- The solved extension minimizes the actual quadratic form in its trace class. -/
theorem stationaryPart_minimizes (hAs : A.IsSymmetric) (x : E) :
    ⟪A (stationaryPart S A c hc hA x), stationaryPart S A c hc hA x⟫_ℝ ≤
      ⟪A x, x⟫_ℝ := by
  have he := energy_split S A c hc hA hAs x (correction S A c hc hA x)
  rw [stationaryPart_eq, sub_add_cancel] at he
  have hp := hA (correction S A c hc hA x : E)
  have hc0 := mul_nonneg hc.le (sq_nonneg ‖(correction S A c hc hA x : E)‖)
  rw [stationaryPart_eq]
  linarith

variable [CompleteSpace E]

/-- A prescribed bounded trial lift followed by the actual stationary projection. -/
def endpointExtension (L : U →L[ℝ] E) : U →L[ℝ] E :=
  (stationaryPart S A c hc hA).comp L

/-- The operator representing the actual stationary endpoint energy. -/
def endpointOperator (L : U →L[ℝ] E) : U →L[ℝ] U :=
  (endpointExtension S A c hc hA L).adjoint.comp
    (A.comp (endpointExtension S A c hc hA L))

theorem endpointOperator_inner (L : U →L[ℝ] E) (x y : U) :
    ⟪endpointOperator S A c hc hA L x, y⟫_ℝ =
      ⟪A (endpointExtension S A c hc hA L x), endpointExtension S A c hc hA L y⟫_ℝ := by
  simp only [endpointOperator, comp_apply, adjoint_inner_left]

/-- Positivity is inherited from the actual displacement form. -/
theorem endpointOperator_positive (hAs : A.IsSymmetric) (L : U →L[ℝ] E) :
    (endpointOperator S A c hc hA L).IsPositive := by
  have hp : A.IsPositive := (ContinuousLinearMap.isPositive_iff A).2
    ⟨hAs, fun x => (mul_nonneg hc.le (sq_nonneg ‖x‖)).trans (hA x)⟩
  exact hp.adjoint_conj (endpointExtension S A c hc hA L)

/-- Any explicit admissible trial controls the endpoint quadratic form. -/
theorem endpointOperator_trial_bound (hAs : A.IsSymmetric) (L : U →L[ℝ] E) (x : U) :
    ⟪endpointOperator S A c hc hA L x, x⟫_ℝ ≤ ⟪A (L x), L x⟫_ℝ := by
  rw [endpointOperator_inner]
  exact stationaryPart_minimizes S A c hc hA hAs (L x)

omit [CompleteSpace E] in
/-- A nonnegative quadratic-form bound gives the same operator-norm bound. -/
theorem positive_norm_le_of_quadratic (B : E →L[ℝ] E) (hB : B.IsPositive)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ⟪B x, x⟫_ℝ ≤ C * ‖x‖ ^ 2) : ‖B‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hC
  intro x y hx hy
  have hx' : ⟪B x, x⟫_ℝ ≤ C := by simpa only [hx, one_pow, mul_one] using hb x
  have hy' : ⟪B y, y⟫_ℝ ≤ C := by simpa only [hy, one_pow, mul_one] using hb y
  have hcross := EulerDNSelection.positive_cross_sq_le B hB x y
  have hprod := mul_le_mul hx' hy' (hB.inner_nonneg_left y) hC
  have hs : |⟪B x, y⟫_ℝ| ^ 2 ≤ C ^ 2 := by
    rw [sq_abs]
    nlinarith only [hcross, hprod]
  have habs := (sq_le_sq₀ (abs_nonneg _) hC).1 hs
  exact (le_abs_self _).trans habs

/-- The endpoint norm is controlled by the energy of the trial, without an inverse norm loss. -/
theorem endpointOperator_norm_le (hAs : A.IsSymmetric) (L : U →L[ℝ] E)
    (C : ℝ) (hC : 0 ≤ C) (hL : ∀ x, ⟪A (L x), L x⟫_ℝ ≤ C * ‖x‖ ^ 2) :
    ‖endpointOperator S A c hc hA L‖ ≤ C := by
  apply positive_norm_le_of_quadratic _ (endpointOperator_positive S A c hc hA hAs L) C hC
  intro x
  exact (endpointOperator_trial_bound S A c hc hA hAs L x).trans (hL x)

end EulerDirichletEndpointReduction
end
end EulerChunkUnit


