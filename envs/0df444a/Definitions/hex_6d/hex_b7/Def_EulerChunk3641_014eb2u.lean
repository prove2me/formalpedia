-- Prove2me | Definitions.hex_6d.hex_b7.Def_EulerChunk3641_014eb2u
-- name    : EulerChunk3641_014eb2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:01:05.164651+00:00
-- url     : https://prove2.me/theorems/6db7b957-6163-5b55-8d52-622918e502b9
-- title:
--   EulerChunk3641_014eb2u
-- statement:
--   EulerChunk3641_014eb2u is a chunk in the Euler development, following the published EulerChunk3641_014ea2u chunk. It continues the argument, importing only that published predecessor chunk.

import Definitions.hex_1d.hex_54.Def_EulerChunk3641_014ea2u

section EulerChunkUnit

/-! The literal corrector preserves joint odd parity under the actual even inverse deformation. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerPacketProfileRecursion
  EulerPacketPiola EulerPacketAngularPotential EulerCylinderSmoothOrbit
open scoped ContDiff

private theorem fderiv_of_even (f : LiftTangent → Space) (hf : ContDiff ℝ ∞ f)
    (he : ∀ z, f (-z) = f z) (z : LiftTangent) : fderiv ℝ f (-z) = -fderiv ℝ f z := by
  have hd := ((hf.differentiable (by simp) (-z)).hasFDerivAt).comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).neg)
  have heq : (fun y => f (-y)) = f := funext he
  have h : fderiv ℝ f z = -fderiv ℝ f (-z) := by
    simpa only [Function.comp_def, heq, comp_neg, comp_id] using hd.fderiv
  simpa only [neg_neg] using congrArg Neg.neg h.symm

namespace Data

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)
  (P : ℝ) [Fact (0 < P)] (A : VectorField) (t : ℝ)

theorem rawPotential_smooth (hA : ContDiff ℝ ∞ (fun y : LiftTangent => A (t,y))) :
    ContDiff ℝ ∞ (fun y : LiftTangent => D.rawPotential P A (t,y)) := by
  have hn (x : Space) : D.normal.field (D.clamp t) x ≠ 0 := by
    intro hz
    have hl := D.normal_lower (D.clamp t) x
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hl
    exact (not_le_of_gt D.normalLower_pos) hl
  exact coveringPotential_contDiff P (Fact.out : 0 < P).le
    (fun x => D.normal.field (D.clamp t) x) (fun y => A (t,y))
    (D.normal.smooth (D.clamp t)) hn hA

variable (hInv : ∀ x, D.FInv.field (D.clamp t) (-x) = D.FInv.field (D.clamp t) x)
  (hA : ContDiff ℝ ∞ (fun y : LiftTangent => A (t,y)))
  (hper : ∀ x, Function.Periodic (fun θ => A (t,(x,θ))) P)
  (hmean : ∀ x, (∫ θ in (0 : ℝ)..P, A (t,(x,θ))) = 0)
  (hodd : ∀ x θ, A (t,(-x,-θ)) = -A (t,(x,θ)))

include hInv hA hper hmean hodd in
theorem rawPotential_even (x : Space) (θ : ℝ) :
    D.rawPotential P A (t,(-x,-θ)) = D.rawPotential P A (t,(x,θ)) := by
  have hn (y : Space) : D.normal.field (D.clamp t) (-y) = D.normal.field (D.clamp t) y := by
    change (D.FInv.field (D.clamp t) (-y)).adjoint D.m₀ = (D.FInv.field (D.clamp t) y).adjoint D.m₀
    rw [hInv]
  exact potential_joint_even P (Fact.out : 0 < P).ne'
    (fun y => D.normal.field (D.clamp t) y) (fun y θ => A (t,(y,θ))) hn
    (fun y => hA.continuous.comp (continuous_const.prodMk continuous_id)) hper hmean hodd x θ

include hInv hA hper hmean hodd in
theorem curlCorrector_odd (x : Space) (θ : ℝ) :
    D.curlCorrector P A (t,(-x,-θ)) = -D.curlCorrector P A (t,(x,θ)) := by
  have he (z : LiftTangent) : D.rawPotential P A (t,-z) = D.rawPotential P A (t,z) :=
    D.rawPotential_even P A t hInv hA hper hmean hodd z.1 z.2
  have hd := fderiv_of_even (fun z : LiftTangent => D.rawPotential P A (t,z))
    (D.rawPotential_smooth P A t hA) he (x,θ)
  change curlOperator
      ((fderiv ℝ (fun z : LiftTangent => D.rawPotential P A (t,z)) (-(x,θ))).comp
        ((ContinuousLinearMap.inl ℝ Space ℝ).comp (D.FInv.field (D.clamp t) (-x)))) =
    -curlOperator
      ((fderiv ℝ (fun z : LiftTangent => D.rawPotential P A (t,z)) (x,θ)).comp
        ((ContinuousLinearMap.inl ℝ Space ℝ).comp (D.FInv.field (D.clamp t) x)))
  rw [hd, hInv, neg_comp, map_neg]

end Data

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

theorem corrector_odd (t : Icc (0 : ℝ) D.T)
    (hInv : ∀ x, D.FInv.field t (-x) = D.FInv.field t x)
    (hA : ∀ x θ, G.vector I (t,(-x,-θ)) = -G.vector I (t,(x,θ))) (x : Space) (θ : ℝ) :
    G.corrector I (t,(-x,-θ)) = -G.corrector I (t,(x,θ)) := by
  rw [← G.curlCorrector_eq I t (-x) (-θ), ← G.curlCorrector_eq I t x θ]
  apply D.curlCorrector_odd P (G.vector I) t
  · simpa only [D.clamp_coe] using hInv
  · exact G.vector_spatial_smooth I t
  · exact G.vector_periodic I t
  · exact G.vector_mean_zero I t
  · exact hA

end Forcing
end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! Joint odd parity of the actual transverse velocity, its time derivative, and its corrector. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerPacketProfileRecursion
  EulerPacketCylinderField EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerCylinderFieldReflection EulerTransverseBoundedFrame

namespace Data

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

theorem frame_even (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (t : Icc (0 : ℝ) D.T) (x : Space) : D.frame.field t (-x) = D.frame.field t x := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [frame,coefficient_apply,hF]

theorem frameDerivative_even (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (t : Icc (0 : ℝ) D.T) (x : Space) : D.frameDerivative.field t (-x) = D.frameDerivative.field t x := by
  rw [D.frame_strain,D.frame_strain,hM,D.frame_even hF]

theorem inverse_even (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (t : Icc (0 : ℝ) D.T) (x : Space) : D.FInv.field t (-x) = D.FInv.field t x := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    D.FInv.field t (-x) v = D.FInv.field t (-x) (D.F.field t x (D.FInv.field t x v)) := by
      rw [D.inverse_right]
    _ = D.FInv.field t (-x) (D.F.field t (-x) (D.FInv.field t x v)) := by rw [hF]
    _ = D.FInv.field t x v := D.inverse_left t (-x) _

theorem normal_even (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (t : Icc (0 : ℝ) D.T) (x : Space) : D.normal.field t (-x) = D.normal.field t x := by
  change (D.FInv.field t (-x)).adjoint D.m₀ = (D.FInv.field t x).adjoint D.m₀
  rw [D.inverse_even hF]

end Data

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

def forcingField : Field P D.T raw where
  path := includePath P D.support D.support_measurable G.path
  orbit := G.path_orbit
  raw_eq := G.raw_eq

omit [CompleteSpace U] in
theorem path_reflection_neg
    (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ)))
    (t : Icc (0 : ℝ) D.T) :
    reflection P (G.path t : CylinderL2 P Space) = -(G.path t : CylinderL2 P Space) :=
  G.forcingField.reflection_neg_of_raw_odd t (hraw t)

variable (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ)))
  (hinit : reflection P (I.value : CylinderL2 P U) = -(I.value : CylinderL2 P U))

include hSym hF hM hraw hinit in
theorem velocityPath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (G.fullVelocityPath I t) = -G.fullVelocityPath I t :=
  EulerSourceCylinderParity.velocity_reflection_neg P D.support D.support_measurable hSym
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    (D.frame_even hF) (D.frameDerivative_even hF hM) G.path I.value (G.path_reflection_neg hraw) hinit t

include hSym hF hM hraw hinit in
theorem derivativePath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (G.fullDerivativePath I t) = -G.fullDerivativePath I t :=
  EulerSourceCylinderParity.velocityDerivative_reflection_neg P D.support D.support_measurable hSym
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    (D.frame_even hF) (D.frameDerivative_even hF hM) G.path I.value (G.path_reflection_neg hraw) hinit t

include hSym hF hM hraw hinit in
theorem vector_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.vector I (t,(-x,-θ)) = -G.vector I (t,(x,θ)) :=
  (G.vectorField I).raw_odd_of_reflection_neg t
    (G.velocityPath_reflection_neg I hSym hF hM hraw hinit t) x θ

include hSym hF hM hraw hinit in
theorem vectorDerivative_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.vectorDerivative I (t,(-x,-θ)) = -G.vectorDerivative I (t,(x,θ)) :=
  (G.vectorDerivativeField I).raw_odd_of_reflection_neg t
    (G.derivativePath_reflection_neg I hSym hF hM hraw hinit t) x θ

include hSym hF hM hraw hinit in
theorem corrector_odd_of_data (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.corrector I (t,(-x,-θ)) = -G.corrector I (t,(x,θ)) :=
  G.corrector_odd I t (D.inverse_even hF t) (G.vector_odd I hSym hF hM hraw hinit t) x θ

end Forcing
end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! Odd compact terminal data propagate through the genuine history and forward primary solve. -/

noncomputable section

namespace EulerTransversePacketPrimary

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderFieldReflection
  EulerTransversePacketProvider EulerTimeIntervalRestriction EulerElapsedTimePathGluing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hY : reflection P (Y.value : CylinderL2 P U) = -(Y.value : CylinderL2 P U))

include hF hM hH hY

theorem forwardInitial_reflection_neg :
    reflection P ((forwardInitial τ hτ hτT B Y).value : CylinderL2 P U) =
      -((forwardInitial τ hτ hτT B Y).value : CylinderL2 P U) :=
  B.coefficients.endpointCoordinate_odd P
    ((D.initial τ hτ hτT.le).frame_even (fun t x => hF (initialInclusion D.T τ hτT.le t) x))
    ((D.initial τ hτ hτT.le).frameDerivative_even
      (fun t x => hF (initialInclusion D.T τ hτT.le t) x)
      (fun t x => hM (initialInclusion D.T τ hτT.le t) x))
    hH Y.value hY ⟨τ,hτ.le,le_rfl⟩

theorem pastVelocity_reflection_neg (t : Icc (0 : ℝ) τ) :
    reflection P (pastVelocity τ hτ hτT B Y t) = -pastVelocity τ hτ hτT B Y t :=
  B.coefficients.endpointVelocity_odd P
    ((D.initial τ hτ hτT.le).frame_even (fun s x => hF (initialInclusion D.T τ hτT.le s) x))
    ((D.initial τ hτ hτT.le).frameDerivative_even
      (fun s x => hF (initialInclusion D.T τ hτT.le s) x)
      (fun s x => hM (initialInclusion D.T τ hτT.le s) x))
    hH Y.value hY t

theorem pastDerivative_reflection_neg (t : Icc (0 : ℝ) τ) :
    reflection P (pastDerivative τ hτ hτT B Y t) = -pastDerivative τ hτ hτT B Y t :=
  B.coefficients.endpointDerivative_odd P
    ((D.initial τ hτ hτT.le).frame_even (fun s x => hF (initialInclusion D.T τ hτT.le s) x))
    ((D.initial τ hτ hτT.le).frameDerivative_even
      (fun s x => hF (initialInclusion D.T τ hτT.le s) x)
      (fun s x => hM (initialInclusion D.T τ hτT.le s) x))
    hH Y.value hY t

include hSym

theorem futureVelocity_reflection_neg (t : Icc (0 : ℝ) (D.T-τ)) :
    reflection P (futureVelocity τ hτ hτT B Y t) = -futureVelocity τ hτ hτT B Y t :=
  (zeroForcing (D.tail τ hτ.le hτT)).velocityPath_reflection_neg (forwardInitial τ hτ hτT B Y) hSym
    (fun s x => hF (tailInclusion D.T τ hτ.le s) x)
    (fun s x => hM (tailInclusion D.T τ hτ.le s) x)
    (by intro s x θ; simp only [Pi.zero_apply,neg_zero])
    (forwardInitial_reflection_neg τ hτ hτT B Y hF hM hH hY) t

theorem futureDerivative_reflection_neg (t : Icc (0 : ℝ) (D.T-τ)) :
    reflection P (futureDerivative τ hτ hτT B Y t) = -futureDerivative τ hτ hτT B Y t :=
  (zeroForcing (D.tail τ hτ.le hτT)).derivativePath_reflection_neg (forwardInitial τ hτ hτT B Y) hSym
    (fun s x => hF (tailInclusion D.T τ hτ.le s) x)
    (fun s x => hM (tailInclusion D.T τ hτ.le s) x)
    (by intro s x θ; simp only [Pi.zero_apply,neg_zero])
    (forwardInitial_reflection_neg τ hτ hτT B Y hF hM hH hY) t

theorem velocityPath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (velocityPath τ hτ hτT B Y t) = -velocityPath τ hτ hτT B Y t :=
  join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y) {u | reflection P u = -u}
    (pastVelocity_reflection_neg τ hτ hτT B Y hF hM hH hY)
    (futureVelocity_reflection_neg τ hτ hτT B Y hSym hF hM hH hY) t

theorem derivativePath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (derivativePath τ hτ hτT B Y t) = -derivativePath τ hτ hτT B Y t :=
  join_mem D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B Y) {u | reflection P u = -u}
    (pastDerivative_reflection_neg τ hτ hτT B Y hF hM hH hY)
    (futureDerivative_reflection_neg τ hτ hτT B Y hSym hF hM hH hY) t

end EulerTransversePacketPrimary
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine nonlinear cylinder products preserve support of their multiplying factor. -/

noncomputable section

namespace EulerCylinderPathProduct

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerLpSupportedSubspace EulerMetricTransport EulerLiftedWeakDerivative
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (S : Set Space) (hS : MeasurableSet S)

/-- Retain the actual values of a continuous path that already has the stated support. -/
def supportedPath (p : C(K,LiftL2 P)) (h : ∀ t, p t ∈ Supported P Space S hS) :
    C(K,Supported P Space S hS) :=
  ⟨fun t => ⟨p t,h t⟩, p.continuous.subtype_mk h⟩

omit [CompactSpace K] in
@[simp] theorem include_supportedPath (p : C(K,LiftL2 P))
    (h : ∀ t, p t ∈ Supported P Space S hS) :
    includePath P S hS (supportedPath P S hS p h) = p := by
  apply ContinuousMap.ext
  intro t
  rfl

variable (p q : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a q))

theorem scalarProductPath_supported_left (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (hs : ∀ t, p t ∈ Supported P Space S hS) (t : K) :
    scalarProductPath P L hL p q hp hq t ∈ Supported P Space S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) _).mpr
  have hzero := (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (p t)).mp (hs t)
  filter_upwards [hzero,scalarProductPath_ae P L hL p q hp hq t,pointField_ae P p hp t]
    with x hz hr hrep hx
  rw [hr, ← hrep, hz hx, map_zero, zero_smul]

theorem scalarProductPath_supported_right (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (hs : ∀ t, q t ∈ Supported P Space S hS) (t : K) :
    scalarProductPath P L hL p q hp hq t ∈ Supported P Space S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) _).mpr
  have hzero := (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (q t)).mp (hs t)
  filter_upwards [hzero,scalarProductPath_ae P L hL p q hp hq t,pointField_ae P q hq t]
    with x hz hr hrep hx
  rw [hr, ← hrep, hz hx, smul_zero]

theorem bilinearProductPath_supported_left (B : Space →L[ℝ] Space →L[ℝ] Space)
    (hs : ∀ t, p t ∈ Supported P Space S hS) (t : K) :
    bilinearProductPath P B p q hp hq t ∈ Supported P Space S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) _).mpr
  have hzero := (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (p t)).mp (hs t)
  filter_upwards [hzero,bilinearProductPath_ae P B p q hp hq t,pointField_ae P p hp t]
    with x hz hr hrep hx
  rw [hr, ← hrep, hz hx, map_zero, zero_apply]

theorem scalarDerivativeProductPath_supported (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (hs : ∀ t, p t ∈ Supported P Space S hS) (i : Fin 4) (t : K) :
    scalarDerivativeProductPath P L hL p q hp hq i t ∈ Supported P Space S hS :=
  scalarProductPath_supported_left P S hS p (derivativePath P q i) hp
    (derivativePath_orbit P q hq i) L hL hs t

theorem advectionPath_supported (hs : ∀ t, p t ∈ Supported P Space S hS) (t : K) :
    advectionPath P p q hp hq t ∈ Supported P Space S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) _).mpr
  have hzero := (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (p t)).mp (hs t)
  filter_upwards [hzero,advectionPath_ae P p q hp hq t,pointField_ae P p hp t]
    with x hz hr hrep hx
  rw [hr, ← hrep, hz hx]
  exact map_zero _

end EulerCylinderPathProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-! Support of a raw packet witness is exactly support of its actual L² path. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpSupportedSubspace EulerMetricTransport

variable {P T : ℝ} [Fact (0 < P)] {raw : EulerPacketProfileRecursion.VectorField}
  (G : Field P T raw) (S : Set Space) (hS : MeasurableSet S)

theorem supported_of_raw_zero
    (h : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) : G.path t ∈ Supported P Space S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (G.path t)).mpr
  filter_upwards [pointField_ae P G.path G.orbit t] with z hz hzs
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have he := G.raw_eq t z.1 θ
  rw [hθ] at he
  exact hz.trans (he.symm.trans (h t z.1 hzs θ))

theorem raw_zero_of_supported (hSc : IsClosed S)
    (h : ∀ t : Icc (0 : ℝ) T, G.path t ∈ Supported P Space S hS)
    (t : Icc (0 : ℝ) T) (x : Space) (hx : x ∉ S) (θ : ℝ) :
    raw (t,(x,θ)) = 0 := by
  rw [G.raw_eq]
  exact EulerCylinderLocalSupport.pointField_zero_outside P S hS G.path G.orbit hSc h t
    (x,(θ : AddCircle P)) hx

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine within-time derivatives inherit the raw field's joint parity, including at the endpoints. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set EulerSmoothLimit EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw raw_t : VectorField}
  (G : Field P T raw) (H : Field P T raw_t)

theorem timeDerivative_parity (hT : 0 < T) (hd : TimeDerivative hT.le G H) (c : ℝ)
    (hpar : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(-x,-θ)) = c • raw (t,(x,θ)))
    (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) : raw_t (t,(-x,-θ)) = c • raw_t (t,(x,θ)) := by
  have h₁ := G.raw_hasDerivWithinAt hT.le H hd t (-x) (-θ)
  have h₂ := (G.raw_hasDerivWithinAt hT.le H hd t x θ).const_smul c
  have h₂' : HasDerivWithinAt (fun r => raw (r,(-x,-θ))) (c • raw_t (t,(x,θ)))
      (Icc (0 : ℝ) T) t := h₂.congr_of_mem (fun r hr => hpar ⟨r,hr⟩ x θ) t.property
  exact (h₁.derivWithin ((uniqueDiffOn_Icc hT) _ t.property)).symm.trans
    (h₂'.derivWithin ((uniqueDiffOn_Icc hT) _ t.property))

theorem timeDerivative_odd (hT : 0 < T) (hd : TimeDerivative hT.le G H)
    (hpar : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ)))
    (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) : raw_t (t,(-x,-θ)) = -raw_t (t,(x,θ)) := by
  simpa only [neg_one_smul] using G.timeDerivative_parity H hT hd (-1)
    (by simpa only [neg_one_smul] using hpar) t x θ

end EulerPacketCylinderField.Field
end
end EulerChunkUnit


