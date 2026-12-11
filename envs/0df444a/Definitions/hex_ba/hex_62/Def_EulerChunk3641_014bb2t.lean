-- Prove2me | Definitions.hex_ba.hex_62.Def_EulerChunk3641_014bb2t
-- name    : EulerChunk3641_014bb2t
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:17:26.427864+00:00
-- url     : https://prove2.me/theorems/ba623f03-96ef-5188-b185-17e9a9cd66f0
-- title:
--   EulerChunk3641_014bb2t
-- statement:
--   EulerChunk3641_014bb2t is the next chunk in the Euler development, following the published EulerChunk3641_014ba2t chunk. It continues the argument, importing only the published predecessor chunk.

import Definitions.hex_b7.hex_c0.Def_EulerChunk3641_014ba2t

section EulerChunkUnit

/-! The actual time derivative and normalized pressure also match at the history/forward junction. -/

noncomputable section

namespace EulerTransversePacketJoin

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerTimeIntervalRestriction EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerLpCylinderPaths EulerLpCylinderRectangular EulerCylinderScalarPrimitive EulerSourceNormalCoefficient
  EulerPacketProfileRecursion EulerTransversePacketProvider
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

omit [Fact (0 < P)] [CompleteSpace U] in
theorem source_coefficient_match {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothCoefficientPath (Icc (0 : ℝ) D.T) V) :
    (A.comp (initialInclusion D.T τ hτT.le)).field ⟨τ,hτ.le,le_rfl⟩ =
      (A.comp (tailInclusion D.T τ hτ.le)).field ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  change A.field ⟨τ,hτ.le,hτT.le⟩ = A.field ⟨τ+0,by linarith,by linarith⟩
  simp only [add_zero]

omit [Fact (0 < P)] [CompleteSpace U] in
theorem normal_match :
    (D.initial τ hτ hτT.le).normal.field ⟨τ,hτ.le,le_rfl⟩ =
      (D.tail τ hτ.le hτT).normal.field ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ :=
  source_coefficient_match τ hτ hτT D.normal

omit [CompleteSpace U] in
theorem forcing_match :
    ((G.initial τ hτ hτT.le).path ⟨τ,hτ.le,le_rfl⟩ : CylinderL2 P Space) =
      ((G.tail τ hτ.le hτT).path ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ : CylinderL2 P Space) := by
  change (G.path ⟨τ,hτ.le,hτT.le⟩ : CylinderL2 P Space) =
    (G.path ⟨τ+0,by linarith,by linarith⟩ : CylinderL2 P Space)
  simp only [add_zero]

/-- The same physical first-order equation determines the same derivative
from the matching velocity and forcing. -/
theorem derivative_match : pastDerivative τ hτ hτT B G ⟨τ,hτ.le,le_rfl⟩ =
    futureDerivative τ hτ hτT B G ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  let Dh := D.initial τ hτ hτT.le
  let Df := D.tail τ hτ.le hτT
  let Gh := G.initial τ hτ hτT.le
  let Gf := G.tail τ hτ.le hτT
  let Bh := B
  let I := forwardInitial τ hτ hτT B G
  let th : Icc (0 : ℝ) τ := ⟨τ,hτ.le,le_rfl⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩
  have hM : Dh.M.field th = Df.M.field tf := source_coefficient_match τ hτ hτT D.M
  have hm : Dh.normal.field th = Df.normal.field tf := normal_match τ hτ hτT
  have hforce : (Gh.path th : CylinderL2 P Space) = (Gf.path tf : CylinderL2 P Space) :=
    forcing_match τ hτ hτT G
  have hv := velocity_match τ hτ hτT B G
  have hh := Bh.balance_ae Gh th
  have hf := EulerSourceCylinderEquation.velocity_balance_ae P D.support D.support_measurable
    Df.T Df.T_pos.le Df.frame Df.frameDerivative Df.frameLower Df.frameLower_pos Df.frame_lower
    Gf.path I.value (fun t x => Df.M.field t x) (fun t x => Df.normal.field t x)
    (HistoryData.normal_ne_zero (D := Df)) Df.frame_tangent Df.frame_range Df.frame_strain tf
  change ∀ᵐ x ∂liftMeasure P,
    pastDerivative τ hτ hτT B G th x+Dh.M.field th x.1 (pastVelocity τ hτ hτT B G th x)+
      ((⟪Dh.normal.field th x.1,(Gh.path th : CylinderL2 P Space) x⟫_ℝ-
        2*⟪Dh.normal.field th x.1,Dh.M.field th x.1 (pastVelocity τ hτ hτT B G th x)⟫_ℝ)/
        ‖Dh.normal.field th x.1‖^2) • Dh.normal.field th x.1 = (Gh.path th : CylinderL2 P Space) x at hh
  change ∀ᵐ x ∂liftMeasure P,
    futureDerivative τ hτ hτT B G tf x+Df.M.field tf x.1 (futureVelocity τ hτ hτT B G tf x)+
      ((⟪Df.normal.field tf x.1,(Gf.path tf : CylinderL2 P Space) x⟫_ℝ-
        2*⟪Df.normal.field tf x.1,Df.M.field tf x.1 (futureVelocity τ hτ hτT B G tf x)⟫_ℝ)/
        ‖Df.normal.field tf x.1‖^2) • Df.normal.field tf x.1 = (Gf.path tf : CylinderL2 P Space) x at hf
  rw [hM,hm,hforce,hv] at hh
  apply Lp.ext
  filter_upwards [hh,hf] with x hx hy
  exact add_right_cancel (add_right_cancel (hx.trans hy.symm))

/-- The normalized pressure integral has the same input scalar L² class on
both sides of the junction. -/
theorem pressure_match : pastPressure τ hτ hτT B G ⟨τ,hτ.le,le_rfl⟩ =
    futurePressure τ hτ hτT B G ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  let Dh := D.initial τ hτ hτT.le
  let Df := D.tail τ hτ.le hτT
  let th : Icc (0 : ℝ) τ := ⟨τ,hτ.le,le_rfl⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩
  have hM : Dh.M.field th = Df.M.field tf := source_coefficient_match τ hτ hτT D.M
  have hm : Dh.normal.field th = Df.normal.field tf := normal_match τ hτ hτT
  have hN : normalFunctional Dh.normal Dh.normalLower Dh.normalLower_pos Dh.normal_lower th =
      normalFunctional Df.normal Df.normalLower Df.normalLower_pos Df.normal_lower tf := by
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    erw [normalFunctional_apply,normalFunctional_apply,hm]
  change primitive P (fullOperatorMap P
      (normalFunctional Dh.normal Dh.normalLower Dh.normalLower_pos Dh.normal_lower th)
      (((G.initial τ hτ hτT.le).path th : CylinderL2 P Space)-(2 : ℝ) •
        fullOperatorMap P (Dh.M.field th) (pastVelocity τ hτ hτT B G th))) =
    primitive P (fullOperatorMap P
      (normalFunctional Df.normal Df.normalLower Df.normalLower_pos Df.normal_lower tf)
      (((G.tail τ hτ.le hτT).path tf : CylinderL2 P Space)-(2 : ℝ) •
        fullOperatorMap P (Df.M.field tf) (futureVelocity τ hτ hτT B G tf)))
  have hforce : ((G.initial τ hτ hτT.le).path th : CylinderL2 P Space) =
      ((G.tail τ hτ.le hτT).path tf : CylinderL2 P Space) := forcing_match τ hτ hτT G
  have hv : pastVelocity τ hτ hτT B G th = futureVelocity τ hτ hτT B G tf :=
    velocity_match τ hτ hτT B G
  rw [hN,hM,hforce,hv]

end EulerTransversePacketJoin
end
end EulerChunkUnit

section EulerChunkUnit

/-! The constructed raw forward field has the prescribed actual initial data. -/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem pointField_zero_of_value_zero (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (t : K) (ht : p t = 0) (x : LiftDomain P) : pointField P p hp t x = 0 := by
  have hrep := pointField_ae P p hp t
  rw [ht] at hrep
  exact congrFun (Measure.eq_of_ae_eq
    (hrep.symm.trans (Lp.coeFn_zero Space 2 (liftMeasure P)))
    (smoothField_continuous P _ (pointField_smooth P p hp t)) continuous_const) x

end EulerCylinderSmoothOrbit

namespace EulerTransversePacketProvider

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerLpCylinderPaths EulerLpCylinderRectangular EulerSourceCylinderEquation
  EulerCylinderSmoothOrbit EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

namespace Forcing

variable {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

theorem coordinatePath_initial : G.coordinatePath I ⟨0,le_rfl,D.T_pos.le⟩ = I.value :=
  coordinates_initial P D.support D.support_measurable D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value

theorem velocityPath_initial :
    G.velocityPath I ⟨0,le_rfl,D.T_pos.le⟩ =
      supportedOperatorMap P D.support D.support_measurable
        (D.frame.field ⟨0,le_rfl,D.T_pos.le⟩) I.value := by
  change supportedOperatorMap P D.support D.support_measurable
    (D.frame.field ⟨0,le_rfl,D.T_pos.le⟩) (G.coordinatePath I ⟨0,le_rfl,D.T_pos.le⟩) = _
  rw [G.coordinatePath_initial I]

theorem vector_initial_of_zero (hi : I.value = 0) (x : Space) (θ : ℝ) :
    G.vector I (0,(x,θ)) = 0 := by
  have hv : G.velocityPath I ⟨0,le_rfl,D.T_pos.le⟩ = 0 := by
    rw [G.velocityPath_initial I,hi,map_zero]
  have hfull : includePath P D.support D.support_measurable (G.velocityPath I)
      ⟨0,le_rfl,D.T_pos.le⟩ = 0 := congrArg Subtype.val hv
  have h := pointField_zero_of_value_zero P
    (includePath P D.support D.support_measurable (G.velocityPath I))
    (G.velocityPath_orbit I) ⟨0,le_rfl,D.T_pos.le⟩ hfull (x,(θ : AddCircle P))
  simpa only [vector,EulerSourceCylinderClassical.field,Data.clamp,
    projIcc_of_mem D.T_pos.le (show (0 : ℝ) ∈ Icc 0 D.T from ⟨le_rfl,D.T_pos.le⟩)] using h

theorem vector_zero_initial (x : Space) (θ : ℝ) :
    G.vector (InitialData.zero P D) (0,(x,θ)) = 0 :=
  G.vector_initial_of_zero (InitialData.zero P D) rfl x θ

end Forcing

theorem highSolve_zero_initial (D : Data U) (raw : VectorField)
    (h : Nonempty (Forcing P D raw)) (x : Space) (θ : ℝ) :
    (highSolve P D (InitialData.zero P D) raw).1 (0,(x,θ)) = 0 := by
  rw [highSolve_of_admissible D (InitialData.zero P D) raw h]
  exact (Classical.choice h).vector_zero_initial x θ

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! Coordinate realization of the actual slow curl and its bounded coefficients. -/

noncomputable section

namespace EulerPacketPiola

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerMeanBoundary EulerPacketCrossProduct EulerCylinderSobolev EulerMeanCoefficients
open scoped BoundedContinuousFunction ContDiff

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance

/-- The coefficient of one genuine spatial derivative in the slow curl. -/
def curlCoefficient (i : Fin 3) : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
  crossOperator.comp ((ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single i 1)).comp
    (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
      : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space)))

@[simp] theorem curlCoefficient_apply (i : Fin 3) (G : Space →L[ℝ] Space) :
    curlCoefficient i G = crossLeft (G.adjoint (EuclideanSpace.single i 1)) := rfl

theorem curlCoefficient_norm (i : Fin 3) : ‖curlCoefficient i‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro G
  rw [curlCoefficient_apply, one_mul]
  calc
    ‖crossLeft (G.adjoint (EuclideanSpace.single i 1))‖ ≤
        ‖G.adjoint (EuclideanSpace.single i 1)‖ := crossLeft_norm_le _
    _ ≤ ‖G.adjoint‖*‖EuclideanSpace.single i (1 : ℝ)‖ := G.adjoint.le_opNorm _
    _ = ‖G‖ := by simp only [PiLp.norm_single, norm_one, mul_one, LinearIsometryEquiv.norm_map]

theorem slowDerivative_coordinates (D : LiftTangent →L[ℝ] Space) (G : Space →L[ℝ] Space) :
    D.comp ((ContinuousLinearMap.inl ℝ Space ℝ).comp G) =
      ∑ i : Fin 3, rankOne ℝ (D (standardDirection i.succ))
        (G.adjoint (EuclideanSpace.single i 1)) := by
  have he (v : Space) :
      (∑ i : Fin 3, ⟪G.adjoint (EuclideanSpace.single i 1),v⟫_ℝ •
        standardDirection i.succ) = (G v,0) := by
    simp_rw [G.adjoint_inner_left, standardDirection_succ]
    apply Prod.ext
    · change (∑ i : Fin 3, ⟪EuclideanSpace.single i 1,G v⟫_ℝ • EuclideanSpace.single i 1) = G v
      ext j
      simp [EuclideanSpace.inner_single_left, Pi.single_apply]
    · simp [Fin.sum_univ_succ]
  apply ContinuousLinearMap.ext
  intro v
  change D (G v,0) = ∑ i : Fin 3, ⟪G.adjoint (EuclideanSpace.single i 1),v⟫_ℝ •
    D (standardDirection i.succ)
  rw [← he v, map_sum]
  simp only [map_smul]

/-- The literal slow curl is a sum of three rectangular coefficient products. -/
theorem curlMatrix_coordinates (D : LiftTangent →L[ℝ] Space) (G : Space →L[ℝ] Space) :
    curlMatrix (D.comp ((ContinuousLinearMap.inl ℝ Space ℝ).comp G)) =
      ∑ i : Fin 3, curlCoefficient i G (D (standardDirection i.succ)) := by
  rw [slowDerivative_coordinates]
  change curlOperator (∑ i : Fin 3, rankOne ℝ (D (standardDirection i.succ))
    (G.adjoint (EuclideanSpace.single i 1))) = _
  rw [map_sum]
  simp only [curlOperator_apply, curlMatrix_rankOne, curlCoefficient_apply, crossLeft_apply]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

def curlCoefficientPath (i : Fin 3) :
    C(K,Space →ᵇ Space →L[ℝ] Space) →L[ℝ] C(K,Space →ᵇ Space →L[ℝ] Space) :=
  ((curlCoefficient i).compLeftContinuousBounded Space).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem curlCoefficientPath_apply (i : Fin 3)
    (G : C(K,Space →ᵇ Space →L[ℝ] Space)) (t : K) (y : Space) :
    curlCoefficientPath i G t y = curlCoefficient i (G t y) := rfl

theorem curlCoefficientPath_norm (i : Fin 3) : ‖curlCoefficientPath (K := K) i‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro G
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg G)).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg G)).mpr
  intro y
  change ‖curlCoefficient i (G t y)‖ ≤ ‖G‖
  exact ((curlCoefficient i).le_of_opNorm_le (curlCoefficient_norm i) (G t y)).trans
    (by simpa only [one_mul] using ((G t).norm_coe_le_norm y).trans (G.norm_coe_le_norm t))

omit [CompactSpace K] in
theorem curlCoefficientPath_translation (i : Fin 3)
    (G : C(K,Space →ᵇ Space →L[ℝ] Space)) (a : Space) :
    translateCoefficientPath (curlCoefficientPath i G) a =
      curlCoefficientPath i (translateCoefficientPath G a) := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro y
  rfl

theorem curlCoefficientPath_orbit (i : Fin 3) (G : C(K,Space →ᵇ Space →L[ℝ] Space))
    (hG : ContDiff ℝ ∞ (translateCoefficientPath G)) :
    ContDiff ℝ ∞ (translateCoefficientPath (curlCoefficientPath i G)) := by
  have he : translateCoefficientPath (curlCoefficientPath i G) =
      fun a => curlCoefficientPath i (translateCoefficientPath G a) :=
    funext (curlCoefficientPath_translation i G)
  rw [he]
  exact (curlCoefficientPath i).contDiff.comp hG

theorem curlCoefficientPath_bound (i : Fin 3) (G : C(K,Space →ᵇ Space →L[ℝ] Space))
    (hG : ContDiff ℝ ∞ (translateCoefficientPath G)) (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G) a‖ ≤ C) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (curlCoefficientPath i G)) a‖ ≤ C := by
  have he : translateCoefficientPath (curlCoefficientPath i G) =
      fun a => curlCoefficientPath i (translateCoefficientPath G a) :=
    funext (curlCoefficientPath_translation i G)
  rw [he]
  have h := (curlCoefficientPath (K := K) i).norm_iteratedFDeriv_comp_left
    (hG.contDiffAt (x := a)) (n := n) ENat.LEInfty.out
  exact h.trans ((mul_le_mul_of_nonneg_right (curlCoefficientPath_norm i) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hb a))

end EulerPacketPiola
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal slow curl as a continuous cylinder L² path with same-radius bounds. -/

noncomputable section

namespace EulerCylinderSlowCurl

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerLiftedWeakDerivative EulerCylinderSmoothOrbit EulerCylinderSobolev
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerMeanCoefficients
  EulerPacketPiola EulerMeanBoundary EulerParameterWordGevrey EulerGevrey
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (LiftTangent →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (LiftTangent →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

variable
  (G : C(K,Space →ᵇ Space →L[ℝ] Space))
  (hG : ContDiff ℝ ∞ (translateCoefficientPath G))
  (p : C(K,LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

def term (i : Fin 3) : C(K,LiftL2 P) :=
  fullMultiplierMap P (curlCoefficientPath i G) (derivativePath P p i.succ)

include hG hp in
theorem term_orbit (i : Fin 3) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (term P G p i)) :=
  product_orbit_contDiff P (curlCoefficientPath i G) (curlCoefficientPath_orbit i G hG)
    (derivativePath P p i.succ) (derivativePath_orbit P p hp i.succ)

def path : C(K,LiftL2 P) := ∑ i : Fin 3, term P G p i

include hG hp in
theorem path_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (path P G p)) := by
  simp only [path, map_sum]
  exact ContDiff.sum (fun i _ => term_orbit P G hG p hp i)

theorem term_ae (i : Fin 3) (t : K) :
    (term P G p i t : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => curlCoefficient i (G t x.1)
        (fieldFDeriv P (pointField P p hp t) x (standardDirection i.succ)) := by
  filter_upwards [EulerLpOperatorField.full_ae (liftMeasure P)
      (fieldLift P (curlCoefficientPath i G t)) (derivativePath P p i.succ t),
    pointField_ae P (derivativePath P p i.succ) (derivativePath_orbit P p hp i.succ) t]
    with x hc hd
  change term P G p i t x = curlCoefficient i (G t x.1) (derivativePath P p i.succ t x) at hc
  rw [hc, hd, pointField_derivativePath P p hp]

theorem path_ae (t : K) :
    (path P G p t : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => curlMatrix ((fieldFDeriv P (pointField P p hp t) x).comp
        ((ContinuousLinearMap.inl ℝ Space ℝ).comp (G t x.1))) := by
  have ht : ∀ᶠ x in ae (liftMeasure P), ∀ i : Fin 3,
      term P G p i t x = curlCoefficient i (G t x.1)
        (fieldFDeriv P (pointField P p hp t) x (standardDirection i.succ)) :=
    Filter.eventually_all.mpr (fun i => term_ae P G p hp i t)
  have hs := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin 3)) (fun i => term P G p i t)
  filter_upwards [hs, ht] with x hs ht
  change (∑ i : Fin 3, term P G p i t) x = _
  rw [hs, curlMatrix_coordinates]
  exact Finset.sum_congr rfl (fun i _ => ht i)

def field (t : K) : LiftDomain P → Space :=
  pointField P (path P G p) (path_orbit P G hG p hp) t

/-- The reconstructed L² path is exactly the classical curl used in the packet. -/
theorem field_formula (t : K) (x : LiftDomain P) :
    field P G hG p hp t x =
      curlMatrix ((fieldFDeriv P (pointField P p hp t) x).comp
        ((ContinuousLinearMap.inl ℝ Space ℝ).comp (G t x.1))) := by
  have he : field P G hG p hp t = fun x =>
      curlMatrix ((fieldFDeriv P (pointField P p hp t) x).comp
        ((ContinuousLinearMap.inl ℝ Space ℝ).comp (G t x.1))) := by
    apply Measure.eq_of_ae_eq
      ((pointField_ae P (path P G p) (path_orbit P G hG p hp) t).symm.trans
        (path_ae P G p hp t))
    · exact smoothField_continuous P _ (pointField_smooth P _ _ t)
    · have hD := (pointField_fderiv_joint_continuous (K := K) P p hp).comp
          ((continuous_const : Continuous (fun _ : LiftDomain P => t)).prodMk continuous_id)
      exact curlOperator.continuous.comp
        (hD.clm_comp (continuous_const.clm_comp ((G t).continuous.comp continuous_fst)))
  exact congrFun he x

theorem field_eq_liftedSlowCurl (F : K → Space → Space ≃L[ℝ] Space)
    (hF : ∀ t y, G t y = (F t y).symm.toContinuousLinearMap) (t : K) :
    field P G hG p hp t = liftedSlowCurl P (F t) (pointField P p hp t) := by
  funext x
  rw [field_formula, hF]
  rfl


end EulerCylinderSlowCurl
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal slow curl as a continuous cylinder L² path with same-radius bounds. -/

noncomputable section

namespace EulerCylinderSlowCurl

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerLiftedWeakDerivative EulerCylinderSmoothOrbit EulerCylinderSobolev
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerMeanCoefficients
  EulerPacketPiola EulerMeanBoundary EulerParameterWordGevrey EulerGevrey
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (LiftTangent →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (LiftTangent →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

variable
  (G : C(K,Space →ᵇ Space →L[ℝ] Space))
  (hG : ContDiff ℝ ∞ (translateCoefficientPath G))
  (p : C(K,LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))


include hG hp in
/-- One spatial derivative consumes one shift; the external radius is unchanged. -/
theorem path_block_bound (q : ℕ) (Rc C R D : ℝ)
    (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hbG : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G) a‖ ≤ C*majorant Rc 0 n)
    (d : ℕ) (hbp : ∀ n, block standardDirection q
      (fun a : LiftTangent => pathTranslate P a p) n 0 ≤ D*majorant R d n) (n : ℕ) :
    block standardDirection q (fun a : LiftTangent => pathTranslate P a (path P G p)) n 0 ≤
      (9*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n := by
  have hdirections (i : Fin 4) : ‖standardDirection i‖ ≤ 1 := by
    cases i using Fin.cases <;> simp [Prod.norm_def]
  have ht (i : Fin 3) :
      block standardDirection q (fun a : LiftTangent => pathTranslate P a (term P G p i)) n 0 ≤
        (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n := by
    have h := product_orbit_block_bound P (curlCoefficientPath i G) (curlCoefficientPath_orbit i G hG)
      standardDirection hdirections q (derivativePath P p i.succ) (derivativePath_orbit P p hp i.succ)
      Rc C R D hRc hC hD hR
      (fun j a => curlCoefficientPath_bound i G hG j (C*majorant Rc 0 j) (hbG j) a)
      (d+1) (derivativePath_majorant P p hp i.succ q R D d hbp) n
    exact h
  let f := fun i : Fin 3 => fun a : LiftTangent => pathTranslate P a (term P G p i)
  have he : (fun a : LiftTangent => pathTranslate P a (path P G p)) = f 0+(f 1+f 2) := by
    funext a
    simp [path, Fin.sum_univ_succ, f]
  rw [he]
  have h₀ := term_orbit P G hG p hp 0
  have h₁ := term_orbit P G hG p hp 1
  have h₂ := term_orbit P G hG p hp 2
  have hs₀ := block_add_le (E := C(K,LiftL2 P)) standardDirection q
    (f 0) (f 1+f 2) h₀ (h₁.add h₂) n (0 : LiftTangent)
  have hs₁ := block_add_le (E := C(K,LiftL2 P)) standardDirection q
    (f 1) (f 2) h₁ h₂ n (0 : LiftTangent)
  have hsum := hs₀.trans (add_le_add (ht 0) (hs₁.trans (add_le_add (ht 1) (ht 2))))
  exact hsum.trans_eq (by ring)


end EulerCylinderSlowCurl
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual within-time differentiation and bounds for the constructed slow-curl path. -/

noncomputable section

namespace EulerCylinderSlowCurl

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerMeanCoefficients EulerPacketPiola EulerParameterWordGevrey EulerGevrey
  EulerVolterraConvolution EulerCylinderSobolev
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] (T : ℝ) (hT : 0 ≤ T)
  (G G₁ : C(Icc (0 : ℝ) T,Space →ᵇ Space →L[ℝ] Space))
  (hG : ContDiff ℝ ∞ (translateCoefficientPath G))
  (hG₁ : ContDiff ℝ ∞ (translateCoefficientPath G₁))
  (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))

def derivative : C(Icc (0 : ℝ) T,LiftL2 P) := path P G₁ p + path P G f

include hG hG₁ hp hf in
theorem derivative_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (derivative P T G G₁ p f)) := by
  simp only [derivative, map_add]
  exact (path_orbit P G₁ hG₁ p hp).add (path_orbit P G hG f hf)

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

variable
  (hGt : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Space,
    HasDerivWithinAt (fun r => extendPath T hT G r y)
      (extendPath T hT G₁ t y) (Icc (0 : ℝ) T) t)
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hp hf hGt hd in
theorem path_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (path P G p))
      (derivative P T G G₁ p f t) (Icc (0 : ℝ) T) t := by
  have hcoeff (i : Fin 3) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) (y : Space) :
      HasDerivWithinAt (fun s => extendPath T hT (curlCoefficientPath i G) s y)
        (extendPath T hT (curlCoefficientPath i G₁) r y) (Icc (0 : ℝ) T) r :=
    (curlCoefficient i).hasFDerivAt.comp_hasDerivWithinAt r (hGt r hr y)
  have hterm (i : Fin 3) : HasDerivWithinAt (extendPath T hT (term P G p i))
      (term P G₁ p i t + term P G f i t) (Icc (0 : ℝ) T) t :=
    fullProduct_hasDerivWithinAt P T hT (curlCoefficientPath i G) (curlCoefficientPath i G₁)
      (hcoeff i) (derivativePath P p i.succ) (derivativePath P f i.succ)
      (wordPath_hasDerivWithinAt P T hT p f hp hf hd (fun _ : Fin 1 => i.succ)) t
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  convert h using 1 <;> try rfl
  simp [derivative, path, Finset.sum_add_distrib]

include hGt hd in
/-- The reconstructed classical curl has the derivative of the actual L² construction. -/
theorem field_hasDerivWithinAt (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    HasDerivWithinAt (fun r => field P G hG p hp (projIcc 0 T hT r) x)
      (pointField P (derivative P T G G₁ p f)
        (derivative_orbit P T G G₁ hG hG₁ p f hp hf) t x) (Icc (0 : ℝ) T) t :=
  pointField_hasDerivWithinAt P T hT (path P G p) (derivative P T G G₁ p f)
    (path_orbit P G hG p hp) (derivative_orbit P T G G₁ hG hG₁ p f hp hf)
    (path_hasDerivWithinAt P T hT G G₁ p f hp hf hGt hd) t x

include hG hG₁ hp hf in
/-- The true curl time derivative retains the same radius and one spatial shift. -/
theorem derivative_block_bound (q : ℕ) (Rc C R D : ℝ)
    (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hbG : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G) a‖ ≤ C*majorant Rc 0 n)
    (hbG₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G₁) a‖ ≤ C*majorant Rc 0 n)
    (d : ℕ)
    (hbp : ∀ n, block standardDirection q (fun a : LiftTangent => pathTranslate P a p) n 0 ≤
      D*majorant R d n)
    (hbf : ∀ n, block standardDirection q (fun a : LiftTangent => pathTranslate P a f) n 0 ≤
      D*majorant R d n) (n : ℕ) :
    block standardDirection q (fun a : LiftTangent => pathTranslate P a (derivative P T G G₁ p f)) n 0 ≤
      (18*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n := by
  have he : (fun a : LiftTangent => pathTranslate P a (derivative P T G G₁ p f)) =
      (fun a : LiftTangent => pathTranslate P a (path P G₁ p)) +
        (fun a : LiftTangent => pathTranslate P a (path P G f)) := by
    funext a
    exact map_add (pathTranslate P a) _ _
  rw [he]
  calc
    _ ≤ block standardDirection q (fun a : LiftTangent => pathTranslate P a (path P G₁ p)) n 0 +
        block standardDirection q (fun a : LiftTangent => pathTranslate P a (path P G f)) n 0 :=
      block_add_le standardDirection q _ _ (path_orbit P G₁ hG₁ p hp) (path_orbit P G hG f hf) n 0
    _ ≤ (9*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n +
        (9*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n :=
      add_le_add (path_block_bound P G₁ hG₁ p hp q Rc C R D hRc hC hD hR hbG₁ d hbp n)
        (path_block_bound P G hG f hf q Rc C R D hRc hC hD hR hbG d hbf n)
    _ = _ := by ring

end EulerCylinderSlowCurl
end
end EulerChunkUnit


