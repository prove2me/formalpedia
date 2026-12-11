-- Prove2me | Definitions.hex_05.hex_e3.Def_EulerChunk3641_014db2t
-- name    : EulerChunk3641_014db2t
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T05:26:54.502828+00:00
-- url     : https://prove2.me/theorems/05e314a7-4048-5e69-9f44-3a0d161b5f90
-- title:
--   EulerChunk3641_014db2t
-- statement:
--   EulerChunk3641_014db2t is a chunk in the Euler development, following the published EulerChunk3641_014da2t chunk. It continues the argument, importing the published predecessor and Mathlib.

import Definitions.hex_15.hex_82.Def_EulerChunk3641_014da2t

section EulerChunkUnit

/-!
The actual primary field on the full history-plus-forward interval.
Only the history interval uses the coercive endpoint solve. The forward
interval uses its true coordinate trace, and gluing preserves the actual
time derivative and the mixed translation orbit.
-/

noncomputable section

namespace EulerTransversePacketPrimary

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerElapsedTimePathGluing
  EulerVolterraConvolution EulerTransversePacketProvider EulerCylinderAngleAverage
  EulerSourceNormalResidualBounds
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

def velocityPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  join D.T τ hτ.le hτT.le (pastVelocity τ hτ hτT B Y) (futureVelocity τ hτ hτT B Y)
    (velocity_match τ hτ hτT B Y)

def derivativePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  join D.T τ hτ.le hτT.le (pastDerivative τ hτ hτT B Y) (futureDerivative τ hτ hτT B Y)
    (derivative_match τ hτ hτT B Y)

def pressurePath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ) :=
  sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    0 (velocityPath τ hτ hτT B Y)

theorem velocityPath_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (velocityPath τ hτ hτT B Y)) :=
  join_orbit_contDiff P D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y)
    (pastVelocity_orbit τ hτ hτT B Y) (futureVelocity_orbit τ hτ hτT B Y)

theorem derivativePath_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (derivativePath τ hτ hτT B Y)) :=
  join_orbit_contDiff P D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B Y)
    (pastDerivative_orbit τ hτ hτT B Y) (futureDerivative_orbit τ hτ hτT B Y)

theorem pressurePath_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (pressurePath τ hτ hτT B Y)) :=
  sourcePressure_contDiff P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    0 (velocityPath τ hτ hτT B Y) (by simpa only [map_zero] using (contDiff_const :
      ContDiff ℝ ∞ (fun _ : LiftTangent => (0 : C(Icc (0 : ℝ) D.T,LiftL2 P)))))
    (velocityPath_orbit τ hτ hτT B Y)

theorem velocityPath_left (t : Icc (0 : ℝ) τ) :
    velocityPath τ hτ hτT B Y ⟨t,t.property.1,t.property.2.trans hτT.le⟩ =
      pastVelocity τ hτ hτT B Y t :=
  join_left D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y) t

theorem derivativePath_left (t : Icc (0 : ℝ) τ) :
    derivativePath τ hτ hτT B Y ⟨t,t.property.1,t.property.2.trans hτT.le⟩ =
      pastDerivative τ hτ hτT B Y t :=
  join_left D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B Y) t

theorem velocityPath_right (t : Icc τ D.T) :
    velocityPath τ hτ hτT B Y ⟨t,hτ.le.trans t.property.1,t.property.2⟩ =
      futureVelocity τ hτ hτT B Y
        ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩ :=
  join_right D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y) t

theorem derivativePath_right (t : Icc τ D.T) :
    derivativePath τ hτ hτT B Y ⟨t,hτ.le.trans t.property.1,t.property.2⟩ =
      futureDerivative τ hτ hτT B Y
        ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩ :=
  join_right D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B Y) t

theorem velocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (velocityPath τ hτ hτT B Y))
      (derivativePath τ hτ hτT B Y t) (Icc (0 : ℝ) D.T) t :=
  join_hasDerivWithinAt D.T τ hτ.le hτT.le
    (pastVelocity τ hτ hτT B Y) (futureVelocity τ hτ hτT B Y) (velocity_match τ hτ hτT B Y)
    (pastDerivative τ hτ hτT B Y) (futureDerivative τ hτ hτT B Y) (derivative_match τ hτ hτT B Y)
    (pastVelocity_time τ hτ hτT B Y) (futureVelocity_time τ hτ hτT B Y) t

theorem velocityPath_supported (t : Icc (0 : ℝ) D.T) :
    velocityPath τ hτ hτT B Y t ∈ Supported P Space D.support D.support_measurable :=
  join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y) _
    (EulerTransversePacketEndpoint.velocityPath_supported B (endpointData τ hτ hτT Y))
    (fun s => ((zeroForcing (D.tail τ hτ.le hτT)).velocityPath (forwardInitial τ hτ hτT B Y) s).property) t

theorem derivativePath_supported (t : Icc (0 : ℝ) D.T) :
    derivativePath τ hτ hτT B Y t ∈ Supported P Space D.support D.support_measurable :=
  join_mem D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B Y) _
    (EulerTransversePacketEndpoint.derivativePath_supported B (endpointData τ hτ hτT Y))
    (fun s => ((zeroForcing (D.tail τ hτ.le hτT)).derivativePath (forwardInitial τ hτ hτT B Y) s).property) t

theorem velocityPath_mean_zero (t : Icc (0 : ℝ) D.T) :
    average P (velocityPath τ hτ hτT B Y t) = 0 := by
  apply join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y)
    {u | average P u = 0} _ _ t
  · exact EulerTransversePacketEndpoint.velocityPath_mean_zero B (endpointData τ hτ hτT Y)
  · intro s
    exact EulerSourceCylinderEquation.velocity_average_zero P D.support D.support_measurable
      (D.T-τ) (sub_pos.mpr hτT).le (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
      (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos (D.tail τ hτ.le hτT).frame_lower
      (zeroForcing (D.tail τ hτ.le hτT)).path (forwardInitial τ hτ hτT B Y).value
      (zeroForcing (D.tail τ hτ.le hτT)).mean_zero (forwardInitial τ hτ hτT B Y).mean_zero s

theorem derivativePath_mean_zero (t : Icc (0 : ℝ) D.T) :
    average P (derivativePath τ hτ hτT B Y t) = 0 := by
  apply join_mem D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B Y)
    {u | average P u = 0} _ _ t
  · exact EulerTransversePacketEndpoint.derivativePath_mean_zero B (endpointData τ hτ hτT Y)
  · intro s
    exact EulerSourceCylinderEquation.velocityDerivative_average_zero P D.support D.support_measurable
      (D.T-τ) (sub_pos.mpr hτT).le (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
      (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos (D.tail τ hτ.le hτT).frame_lower
      (zeroForcing (D.tail τ hτ.le hτT)).path (forwardInitial τ hτ hτT B Y).value
      (zeroForcing (D.tail τ hτ.le hτT)).mean_zero (forwardInitial τ hτ hτT B Y).mean_zero s

end EulerTransversePacketPrimary
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The actual joined primary solves the homogeneous transverse equation.
The physical normal field is pointwise; it is never treated as one L²
vector. All equations below are for genuine cylinder representatives.
-/

noncomputable section

namespace EulerTransversePacketPrimary

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerTransversePacketProvider EulerTimeIntervalRestriction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

theorem balance_ae (t : Icc (0 : ℝ) D.T) :
    ∀ᵐ x ∂liftMeasure P,
      derivativePath τ hτ hτT B Y t x+D.M.field t x.1 (velocityPath τ hτ hτT B Y t x)+
        (-(2*⟪D.normal.field t x.1,D.M.field t x.1 (velocityPath τ hτ hτT B Y t x)⟫_ℝ)/
          ‖D.normal.field t x.1‖^2) • D.normal.field t x.1 = 0 := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    have hv : velocityPath τ hτ hτT B Y t = pastVelocity τ hτ hτT B Y th :=
      velocityPath_left τ hτ hτT B Y th
    have hd : derivativePath τ hτ hτT B Y t = pastDerivative τ hτ hτT B Y th :=
      derivativePath_left τ hτ hτT B Y th
    rw [hv,hd]
    exact past_balance_ae τ hτ hτT B Y th
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    let tf : Icc (0 : ℝ) (D.T-τ) :=
      ⟨(t : ℝ)-τ,sub_nonneg.mpr tr.property.1,sub_le_sub_right t.property.2 τ⟩
    have hv : velocityPath τ hτ hτT B Y t = futureVelocity τ hτ hτT B Y tf :=
      velocityPath_right τ hτ hτT B Y tr
    have hd : derivativePath τ hτ hτT B Y t = futureDerivative τ hτ hτT B Y tf :=
      derivativePath_right τ hτ hτT B Y tr
    have hidx : tailInclusion D.T τ hτ.le tf = t := by
      apply Subtype.ext
      change τ+((t : ℝ)-τ) = (t : ℝ)
      ring
    have hM : (D.tail τ hτ.le hτT).M.field tf = D.M.field t := by
      change D.M.field (tailInclusion D.T τ hτ.le tf) = D.M.field t
      rw [hidx]
    have hm : (D.tail τ hτ.le hτT).normal.field tf = D.normal.field t := by
      change D.normal.field (tailInclusion D.T τ hτ.le tf) = D.normal.field t
      rw [hidx]
    have he := future_balance_ae τ hτ hτT B Y tf
    rw [hM,hm,← hv,← hd] at he
    exact he

theorem tangent_ae (t : Icc (0 : ℝ) D.T) :
    ∀ᵐ x ∂liftMeasure P,
      ⟪D.normal.field t x.1,velocityPath τ hτ hτT B Y t x⟫_ℝ = 0 := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    have hv : velocityPath τ hτ hτT B Y t = pastVelocity τ hτ hτT B Y th :=
      velocityPath_left τ hτ hτT B Y th
    rw [hv]
    filter_upwards [EulerTransversePacketEndpoint.velocityPath_ae B (endpointData τ hτ hτT Y) th]
      with x hx
    change pastVelocity τ hτ hτT B Y th x = _ at hx
    rw [hx]
    exact (D.initial τ hτ hτT.le).frame_tangent th x.1 _
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    let tf : Icc (0 : ℝ) (D.T-τ) :=
      ⟨(t : ℝ)-τ,sub_nonneg.mpr tr.property.1,sub_le_sub_right t.property.2 τ⟩
    let Df := D.tail τ hτ.le hτT
    have hv : velocityPath τ hτ hτT B Y t = futureVelocity τ hτ hτT B Y tf :=
      velocityPath_right τ hτ hτT B Y tr
    have hidx : tailInclusion D.T τ hτ.le tf = t := by
      apply Subtype.ext
      change τ+((t : ℝ)-τ) = (t : ℝ)
      ring
    have hm : Df.normal.field tf = D.normal.field t := by
      change D.normal.field (tailInclusion D.T τ hτ.le tf) = D.normal.field t
      rw [hidx]
    rw [hv,← hm]
    filter_upwards [EulerSourceCylinderEquation.velocity_ae P D.support D.support_measurable
      Df.T Df.T_pos.le Df.frame Df.frameDerivative Df.frameLower Df.frameLower_pos Df.frame_lower
      (zeroForcing Df).path (forwardInitial τ hτ hτT B Y).value tf] with x hx
    change futureVelocity τ hτ hτT B Y tf x = _ at hx
    rw [hx]
    exact Df.frame_tangent tf x.1 _

end EulerTransversePacketPrimary
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual odd terminal data give odd endpoint histories under even coefficients. -/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set ContinuousLinearMap EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerCylinderFieldReflection

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)
  (hQ : ∀ t x, D.Q t (-x) = D.Q t x)
  (hQ₁ : ∀ t x, D.Q₁ t (-x) = D.Q₁ t x)
  (hH : ∀ t x, D.H t (-x) = D.H t x)
  (Y : CylinderL2 P U) (hY : reflection P Y = -Y)

include hQ₁ hY in
omit [CompleteSpace U] [CompleteSpace E] in
theorem endpointForcing_odd (t : Icc (0 : ℝ) T) :
    reflection P (D.endpointForcing P Y t) = -D.endpointForcing P Y t := by
  change reflection P ((2 : ℝ) • fullOperatorMap P (D.Q₁ t) (T⁻¹ • Y)) =
    -((2 : ℝ) • fullOperatorMap P (D.Q₁ t) (T⁻¹ • Y))
  rw [map_smul,reflection_fullOperator P (D.Q₁ t) (hQ₁ t),map_smul,hY,smul_neg,map_neg,smul_neg]

include hQ hQ₁ hH hY

theorem endpointCoordinate_odd (t : Icc (0 : ℝ) T) :
    reflection P (D.endpointCoordinate P Y t) = -D.endpointCoordinate P Y t := by
  rw [D.endpointCoordinate_eq_const_sub P Y t,map_sub,map_smul,hY,smul_neg,
    D.velocityPath_odd P hQ hQ₁ hH (D.endpointForcing P Y) (D.endpointForcing_odd P hQ₁ Y hY) t]
  module

theorem endpointAcceleration_odd (t : Icc (0 : ℝ) T) :
    reflection P (D.endpointAcceleration P Y t) = -D.endpointAcceleration P Y t := by
  rw [D.endpointAcceleration_eq_forced P Y,ContinuousMap.neg_apply,map_neg,
    D.accelerationPath_odd P hQ hQ₁ hH (D.endpointForcing P Y) (D.endpointForcing_odd P hQ₁ Y hY) t]

theorem endpointVelocity_odd (t : Icc (0 : ℝ) T) :
    reflection P (D.endpointVelocity P Y t) = -D.endpointVelocity P Y t := by
  change reflection P (fullOperatorMap P (D.Q t) (D.endpointCoordinate P Y t)) = _
  rw [reflection_fullOperator P (D.Q t) (hQ t),D.endpointCoordinate_odd P hQ hQ₁ hH Y hY t,map_neg]
  rfl

theorem endpointDerivative_odd (t : Icc (0 : ℝ) T) :
    reflection P (D.endpointDerivative P Y t) = -D.endpointDerivative P Y t := by
  change reflection P (fullOperatorMap P (D.Q₁ t) (D.endpointCoordinate P Y t)+
    fullOperatorMap P (D.Q t) (D.endpointAcceleration P Y t)) = _
  rw [map_add,reflection_fullOperator P (D.Q₁ t) (hQ₁ t),reflection_fullOperator P (D.Q t) (hQ t),
    D.endpointCoordinate_odd P hQ hQ₁ hH Y hY t,D.endpointAcceleration_odd P hQ hQ₁ hH Y hY t,
    map_neg,map_neg]
  exact (neg_add _ _).symm

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Independence and symmetries of the actual forward solve

The forced solution is independent of the selected homogeneous fundamental
representation. Consequently coefficient symmetries pass to the solution
without assuming any corresponding symmetry of that representation.
-/

noncomputable section

namespace EulerLinearDuhamel

open Set ContinuousLinearMap EulerContinuousTimeIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}

namespace Evolution

/-- The true forced path is independent of the fundamental evolution chosen to represent it. -/
theorem solution_independent (U V : Evolution T hT B) (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    U.solution f a₀ = V.solution f a₀ := by
  ext t
  exact V.solution_unique f a₀ (U.solutionReal f a₀) (U.solution_derivative f a₀)
    (U.solution_initial f a₀) t

/-- Sign reversal of both data reverses the actual solution. -/
theorem solution_neg (U : Evolution T hT B) (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    U.solution (-f) (-a₀) = -U.solution f a₀ := by
  rw [U.solution_eq_operators, U.solution_eq_operators, map_neg, map_neg, neg_add]

/-- Zero data vanish identically. -/
@[simp] theorem solution_zero (U : Evolution T hT B) :
    U.solution (0 : C(Icc (0 : ℝ) T,E)) 0 = 0 := by
  rw [U.solution_eq_operators, map_zero, map_zero, add_zero]

end Evolution

variable {P : Type*} (T : ℝ) (hT : 0 ≤ T)
  (B : P → C(Icc (0 : ℝ) T,E →L[ℝ] E)) (U : ∀ x, Evolution T hT (B x))

/-- Reflection or any other parameter symmetry is inherited from coefficients
and data; no regularity or symmetry of the chosen propagators is required. -/
theorem solution_odd_under (σ : P → P) (hB : ∀ x, B (σ x) = B x)
    (f : P → C(Icc (0 : ℝ) T,E)) (a₀ : P → E)
    (hf : ∀ x, f (σ x) = -f x) (ha₀ : ∀ x, a₀ (σ x) = -a₀ x) (x : P) :
    (U (σ x)).solution (f (σ x)) (a₀ (σ x)) = -(U x).solution (f x) (a₀ x) := by
  have he := (U x).frozen_solution (U (σ x)) (f (σ x)) (a₀ (σ x))
  have hm : multiplier (0 : C(Icc (0 : ℝ) T,E →L[ℝ] E)) = 0 := by
    ext p t
    rfl
  have hcoeff : B (σ x)-B x = 0 := by rw [hB x, sub_self]
  rw [hcoeff, hm, zero_apply, add_zero] at he
  calc
    (U (σ x)).solution (f (σ x)) (a₀ (σ x)) =
        (U x).initialOperator (a₀ (σ x)) + (U x).forcingOperator (f (σ x)) := he
    _ = -((U x).initialOperator (a₀ x) + (U x).forcingOperator (f x)) := by
      rw [hf x, ha₀ x, map_neg, map_neg, neg_add]
    _ = -(U x).solution (f x) (a₀ x) := by rw [(U x).solution_eq_operators]

/-- The actual forward solution stays in the union of the supports of its data. -/
theorem solution_support_subset (f : P → C(Icc (0 : ℝ) T,E)) (a₀ : P → E) :
    Function.support (fun x => (U x).solution (f x) (a₀ x)) ⊆
      Function.support f ∪ Function.support a₀ := by
  intro x hx
  by_cases hf : f x = 0
  · by_cases ha : a₀ x = 0
    · have hz : (U x).solution (f x) (a₀ x) = 0 := by rw [hf, ha, Evolution.solution_zero]
      exact (hx hz).elim
    · exact Or.inr ha
  · exact Or.inl hf

end EulerLinearDuhamel
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual supported forward evolution preserves joint odd parity for even coefficients. -/

noncomputable section

namespace EulerCylinderForwardParity

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerLpCylinderRectangular EulerLpCylinderCoefficients EulerCylinderFieldReflection EulerLinearDuhamel
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (S : Set Space) (hS : MeasurableSet S) (hSym : ∀ x, -x ∈ S ↔ x ∈ S)
  (T : ℝ) (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V))
  (hB : ∀ t x, B t (-x) = B t x)
  (U : Evolution T hT (liftedOperatorPath P S hS T B))

include hB in
theorem solution_reflection (f : C(Icc (0 : ℝ) T,Supported P V S hS)) (a₀ : Supported P V S hS) :
    supportedPathReflection P S hS hSym (U.solution f a₀) =
      U.solution (supportedPathReflection P S hS hSym f) (supportedReflection P S hS hSym a₀) := by
  apply (U.solution_map U (supportedReflection P S hS hSym) _ f a₀).symm
  intro t u
  change liftedOperator P S hS (B t) (supportedReflection P S hS hSym u) =
    supportedReflection P S hS hSym (liftedOperator P S hS (B t) u)
  rw [← supportedOperator_eq_square]
  exact (supportedReflection_operator P S hS hSym (B t) (hB t) u).symm

include hB in
theorem solution_reflection_neg (f : C(Icc (0 : ℝ) T,Supported P V S hS))
    (a₀ : Supported P V S hS)
    (hf : ∀ t, supportedReflection P S hS hSym (f t) = -f t)
    (ha₀ : supportedReflection P S hS hSym a₀ = -a₀) (t : Icc (0 : ℝ) T) :
    supportedReflection P S hS hSym (U.solution f a₀ t) = -U.solution f a₀ t := by
  have hfp : supportedPathReflection P S hS hSym f = -f := by
    apply ContinuousMap.ext
    exact hf
  have he := solution_reflection P S hS hSym T hT B hB U f a₀
  rw [hfp,ha₀,U.solution_neg] at he
  exact congrArg (fun p : C(Icc (0 : ℝ) T,Supported P V S hS) => p t) he

include hB hSym in
theorem solution_full_reflection_neg (f : C(Icc (0 : ℝ) T,Supported P V S hS))
    (a₀ : Supported P V S hS)
    (hf : ∀ t, reflection P (f t : CylinderL2 P V) = -(f t : CylinderL2 P V))
    (ha₀ : reflection P (a₀ : CylinderL2 P V) = -(a₀ : CylinderL2 P V)) (t : Icc (0 : ℝ) T) :
    reflection P (U.solution f a₀ t : CylinderL2 P V) = -(U.solution f a₀ t : CylinderL2 P V) := by
  have h := solution_reflection_neg P S hS hSym T hT B hB U f a₀
    (fun r => Subtype.ext (hf r)) (Subtype.ext ha₀) t
  exact congrArg (fun u : Supported P V S hS => (u : CylinderL2 P V)) h

end EulerCylinderForwardParity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Reflection parity of the actual Gram-projected source evolution and its physical velocity. -/

noncomputable section

namespace EulerSourceCylinderParity

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerMeanCoefficients
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerSourceForwardCoefficient EulerBoundedFieldForwardGenerator EulerTransverseGramInverse
  EulerSourceCylinderForcing EulerSourceCylinderForward EulerSourceCylinderEquation
  EulerCylinderFieldReflection EulerCylinderForwardParity
open scoped BoundedContinuousFunction

section Coefficients

variable {K U E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (Q Q₁ : SmoothCoefficientPath K (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)

theorem sourceForcing_even (hE : ∀ t x, Q.field t (-x) = Q.field t x) (t : K) (x : Space) :
    sourceForcing Q c hc hQ t (-x) = sourceForcing Q c hc hQ t x := by
  simp only [sourceForcing, leftInversePath_apply, hE]

theorem sourceGenerator_even (hE : ∀ t x, Q.field t (-x) = Q.field t x)
    (hE₁ : ∀ t x, Q₁.field t (-x) = Q₁.field t x) (t : K) (x : Space) :
    sourceGenerator Q Q₁ c hc hQ t (-x) = sourceGenerator Q Q₁ c hc hQ t x := by
  simp only [sourceGenerator, generatorPath_apply, hE, hE₁]

end Coefficients

section Evolution

variable (P : ℝ) [Fact (0 < P)]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set Space) (hS : MeasurableSet S) (hSym : ∀ x, -x ∈ S ↔ x ∈ S)
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (hE : ∀ t x, Q.field t (-x) = Q.field t x)
  (hE₁ : ∀ t x, Q₁.field t (-x) = Q₁.field t x)
  (f : C(Icc (0 : ℝ) T,Supported P E S hS)) (a₀ : Supported P U S hS)
  (hf : ∀ t, reflection P (f t : CylinderL2 P E) = -(f t : CylinderL2 P E))
  (ha₀ : reflection P (a₀ : CylinderL2 P U) = -(a₀ : CylinderL2 P U))

include hE hf in
theorem projectedForcing_reflection_neg (t : Icc (0 : ℝ) T) :
    reflection P (projectedForcing P S hS Q c hc hQ f t : CylinderL2 P U) =
      -(projectedForcing P S hS Q c hc hQ f t : CylinderL2 P U) := by
  change reflection P (fullOperatorMap P (sourceForcing Q c hc hQ t) (f t : CylinderL2 P E)) =
    -fullOperatorMap P (sourceForcing Q c hc hQ t) (f t : CylinderL2 P E)
  rw [reflection_fullOperator P _ (sourceForcing_even Q c hc hQ hE t), hf, map_neg]

include hSym hE hE₁ hf ha₀ in
theorem coordinates_reflection_neg (t : Icc (0 : ℝ) T) :
    reflection P (coordinates P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U) =
      -(coordinates P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U) :=
  solution_full_reflection_neg P S hS hSym T hT (sourceGenerator Q Q₁ c hc hQ)
    (sourceGenerator_even Q Q₁ c hc hQ hE hE₁)
    (evolution P T hT Q Q₁ c hc hQ S hS) (projectedForcing P S hS Q c hc hQ f) a₀
    (projectedForcing_reflection_neg P S hS T Q c hc hQ hE f hf) ha₀ t

include hSym hE hE₁ hf ha₀ in
theorem velocity_reflection_neg (t : Icc (0 : ℝ) T) :
    reflection P (velocity P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P E) =
      -(velocity P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P E) := by
  change reflection P (fullOperatorMap P (Q.field t)
      (coordinates P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U)) = _
  rw [reflection_fullOperator P _ (hE t),
    coordinates_reflection_neg P S hS hSym T hT Q Q₁ c hc hQ hE hE₁ f a₀ hf ha₀, map_neg]
  rfl

include hSym hE hE₁ hf ha₀ in
theorem coordinateDerivative_reflection_neg (t : Icc (0 : ℝ) T) :
    reflection P (coordinateDerivative P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U) =
      -(coordinateDerivative P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U) := by
  change reflection P
    (fullOperatorMap P (sourceGenerator Q Q₁ c hc hQ t)
        (coordinates P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U) +
      fullOperatorMap P (sourceForcing Q c hc hQ t) (f t : CylinderL2 P E)) = _
  rw [map_add, reflection_fullOperator P _ (sourceGenerator_even Q Q₁ c hc hQ hE hE₁ t),
    reflection_fullOperator P _ (sourceForcing_even Q c hc hQ hE t),
    coordinates_reflection_neg P S hS hSym T hT Q Q₁ c hc hQ hE hE₁ f a₀ hf ha₀,
    hf, map_neg, map_neg, ← neg_add]
  rfl

include hSym hE hE₁ hf ha₀ in
theorem velocityDerivative_reflection_neg (t : Icc (0 : ℝ) T) :
    reflection P (velocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P E) =
      -(velocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P E) := by
  change reflection P
    (fullOperatorMap P (Q₁.field t)
        (coordinates P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U) +
      fullOperatorMap P (Q.field t)
        (coordinateDerivative P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U)) = _
  rw [map_add, reflection_fullOperator P _ (hE₁ t), reflection_fullOperator P _ (hE t),
    coordinates_reflection_neg P S hS hSym T hT Q Q₁ c hc hQ hE hE₁ f a₀ hf ha₀,
    coordinateDerivative_reflection_neg P S hS hSym T hT Q Q₁ c hc hQ hE hE₁ f a₀ hf ha₀,
    map_neg, map_neg, ← neg_add]
  rfl

end Evolution
end EulerSourceCylinderParity
end
end EulerChunkUnit


