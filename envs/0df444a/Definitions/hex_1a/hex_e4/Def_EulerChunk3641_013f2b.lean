-- Prove2me | Definitions.hex_1a.hex_e4.Def_EulerChunk3641_013f2b
-- name    : EulerChunk3641_013f2b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:03:34.755429+00:00
-- url     : https://prove2.me/theorems/1ae4a94a-183f-5176-908b-c162b79ac153
-- title:
--   EulerChunk3641_013f2b
-- statement:
--   EulerChunk3641_013f2b is the next chunk in the Euler development, following the published chunk 013eb2. It is a fresh-name narrowed replacement for the burned 013f2 (which timed out server-side), importing only the published 013eb2 predecessor.

import Definitions.hex_08.hex_12.Def_EulerChunk3641_013eb2

section EulerChunkUnit

/-!
The actual nonzero-terminal stationary displacement satisfies source (10).
Its coordinate velocity solves the very same homogeneous first-order
generator used by the packet's forward inverse.  The identity is proved by
differentiating the constructed momentum, including the endpoint derivatives.
-/

noncomputable section


namespace EulerTransverseEndpointEquation

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTransverseGramInverse EulerTransverseGramPath
  EulerTransverseInitialCoordinates EulerTransverseStrongAlgebra
  EulerTransverseMomentumRegularity EulerTransverseEndpointMomentum
  EulerTransverseEndpointVelocity EulerTransverseEndpointDifferentiation
  EulerTransverseEndpointEnergy EulerTransverseForwardInverse EulerLinearDuhamel

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)
  (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))

theorem rawCoordinateAcceleration_projected (hTpos : 0 < T)
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (hd₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))
    (u : TimeLp T E)
    (hweak : ∀ v : TimeLp T U, initialTrace T hT v = 0 →
      ⟪momentum T hT Q u, v⟫_ℝ =
        -⟪initialMomentumForcing T hT Q Q₁ H u, primitiveTimeLp T hT v⟫_ℝ)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = initialRealPrimitive T u t)
    (t : Icc (0 : ℝ) T) :
    gram (Q t) (rawCoordinateAcceleration T hT Q Q₁ Q₂ c hc hQ H u t) =
      (Q t).adjoint (0 - (2 : ℝ) • Q₁ t (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t)) := by
  have hp := momentumPath_hasDerivWithinAt T hT Q Q₁ c hc hQ H hTpos hd u hweak huRange t
  have hξ := initialCoordinates_hasDerivWithinAt T hT Q Q₁ c hc hQ H hTpos hd u hweak huRange t
  have hv := coordinateVelocityPath_hasDerivWithinAt_raw T hT Q Q₁ Q₂ c hc hQ H
    hTpos hd hd₁ u hweak huRange t
  have hG := gramPath_hasDerivWithinAt T Q Q₁ hT hd t
  have hC := mixedPath_hasDerivWithinAt T Q Q₁ Q₂ hT hd hd₁ t
  have hb := (hG.clm_apply hv).add (hC.clm_apply hξ)
  change HasDerivWithinAt
    (fun s => extendPath T hT (gramPath T Q) s (coordinateVelocityPath T hT Q Q₁ c hc hQ H u s) +
      extendPath T hT (mixedPath T Q Q₁) s (initialCoordinates T hT Q c hc hQ u s)) _ _ _ at hb
  have he : (fun s => extendPath T hT (gramPath T Q) s
        (coordinateVelocityPath T hT Q Q₁ c hc hQ H u s) +
      extendPath T hT (mixedPath T Q Q₁) s (initialCoordinates T hT Q c hc hQ u s)) =
        momentumPath T hT Q Q₁ H u :=
    funext (coordinateMomentum_identity T hT Q Q₁ c hc hQ H u)
  rw [he] at hb
  have hbal := (hp.derivWithin ((uniqueDiffOn_Icc hTpos) t t.property)).symm.trans
    (hb.derivWithin ((uniqueDiffOn_Icc hTpos) t t.property))
  have hη := initialCoordinates_reconstruct T hT Q c hc hQ u huRange t
  simp only [momentumDerivativePath, extendPath, projIcc_of_mem hT t.property] at hbal
  rw [← hη] at hbal
  apply projected_equation_of_momentum_balance (Q t) (Q₁ t) (Q₂ t) (H t)
    (initialCoordinates T hT Q c hc hQ u t) (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t)
    (rawCoordinateAcceleration T hT Q Q₁ Q₂ c hc hQ H u t)
    (physicalVelocityPath T hT Q Q₁ c hc hQ H u t) 0
  · simp only [physicalVelocityPath, extendPath, projIcc_of_mem hT t.property]
  · exact hframe t
  · change _ =
      ((Q₁ t).adjoint.comp (Q t) + (Q t).adjoint.comp (Q₁ t))
        (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t) +
      gram (Q t) (rawCoordinateAcceleration T hT Q Q₁ Q₂ c hc hQ H u t) +
      (((Q₁ t).adjoint.comp (Q₁ t) + (Q t).adjoint.comp (Q₂ t))
        (initialCoordinates T hT Q c hc hQ u t) +
        (Q t).adjoint (Q₁ t (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t))) at hbal
    simpa only [map_zero, add_zero, add_assoc] using hbal

theorem rawCoordinateAcceleration_eq_generator (hTpos : 0 < T)
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (hd₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))
    (u : TimeLp T E)
    (hweak : ∀ v : TimeLp T U, initialTrace T hT v = 0 →
      ⟪momentum T hT Q u, v⟫_ℝ =
        -⟪initialMomentumForcing T hT Q Q₁ H u, primitiveTimeLp T hT v⟫_ℝ)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = initialRealPrimitive T u t)
    (t : Icc (0 : ℝ) T) :
    rawCoordinateAcceleration T hT Q Q₁ Q₂ c hc hQ H u t =
      generator T Q Q₁ c hc hQ t (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t) := by
  have he := congrArg (gramInverse (Q t) c hc (hQ t))
    (rawCoordinateAcceleration_projected T hT Q Q₁ Q₂ c hc hQ H
      hTpos hd hd₁ hframe u hweak huRange t)
  rw [inverse_gram_apply] at he
  change _ = (-2 : ℝ) • gramInverse (Q t) c hc (hQ t)
    ((Q t).adjoint (Q₁ t (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t)))
  simpa only [map_sub, map_zero, map_smul, zero_sub, neg_smul, map_neg] using he

/-- Equation (10) for the actual coordinate displacement, written as the
first-order equation for its genuine derivative. -/
theorem coordinateVelocityPath_hasDerivWithinAt_generator (hTpos : 0 < T)
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (hd₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))
    (u : TimeLp T E)
    (hweak : ∀ v : TimeLp T U, initialTrace T hT v = 0 →
      ⟪momentum T hT Q u, v⟫_ℝ =
        -⟪initialMomentumForcing T hT Q Q₁ H u, primitiveTimeLp T hT v⟫_ℝ)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = initialRealPrimitive T u t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (coordinateVelocityPath T hT Q Q₁ c hc hQ H u)
      (generator T Q Q₁ c hc hQ t (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t))
      (Icc (0 : ℝ) T) t := by
  have hdv := coordinateVelocityPath_hasDerivWithinAt_raw T hT Q Q₁ Q₂ c hc hQ H
    hTpos hd hd₁ u hweak huRange t
  rwa [rawCoordinateAcceleration_eq_generator T hT Q Q₁ Q₂ c hc hQ H
    hTpos hd hd₁ hframe u hweak huRange t] at hdv

/-- The stationary history velocity is the same actual solution as the packet's
homogeneous forward inverse, whenever both are placed on this time interval. -/
theorem coordinateVelocity_eq_forward (hTpos : 0 < T)
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (hd₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))
    (u : TimeLp T E)
    (hweak : ∀ v : TimeLp T U, initialTrace T hT v = 0 →
      ⟪momentum T hT Q u, v⟫_ℝ =
        -⟪initialMomentumForcing T hT Q Q₁ H u, primitiveTimeLp T hT v⟫_ℝ)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = initialRealPrimitive T u t)
    (evolution : Evolution T hT (generator T Q Q₁ c hc hQ)) (t : Icc (0 : ℝ) T) :
    coordinateVelocityPath T hT Q Q₁ c hc hQ H u t =
      coordinates T hT Q Q₁ c hc hQ evolution 0
        (coordinateVelocityPath T hT Q Q₁ c hc hQ H u 0) t := by
  change _ = evolution.solution (forcingOperator T Q c hc hQ 0)
    (coordinateVelocityPath T hT Q Q₁ c hc hQ H u 0) t
  rw [map_zero]
  apply evolution.solution_unique 0 _ (coordinateVelocityPath T hT Q Q₁ c hc hQ H u) _ rfl t
  intro s
  simpa only [ContinuousMap.zero_apply, add_zero] using
    coordinateVelocityPath_hasDerivWithinAt_generator T hT Q Q₁ Q₂ c hc hQ H
      hTpos hd hd₁ hframe u hweak huRange s

/-- The nonzero-terminal inverse used in activation has genuine first and
second coordinate derivatives satisfying the source's homogeneous equation. -/
theorem endpoint_coordinate_equation (hTpos : 0 < T)
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (hd₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))
    (m : Icc (0 : ℝ) T → E) (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
    (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : V →L[ℝ] TimeLp T E)
    (hL : ∀ Y t, ⟪m t, initialPrimitive T hT (L Y) t⟫_ℝ = 0)
    (Y : V) (t : Icc (0 : ℝ) T) :
    let u := endpointDerivative T hT m H K hK hH hsmall L Y
    HasDerivWithinAt (initialCoordinates T hT Q c hc hQ u)
        (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t) (Icc (0 : ℝ) T) t ∧
      HasDerivWithinAt (coordinateVelocityPath T hT Q Q₁ c hc hQ H u)
        (generator T Q Q₁ c hc hQ t (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t))
        (Icc (0 : ℝ) T) t := by
  let u := endpointDerivative T hT m H K hK hH hsmall L Y
  have huRange : ∀ s : Icc (0 : ℝ) T, ∃ x : U, Q s x = initialRealPrimitive T u s := by
    intro s
    exact hRange s _ (endpointDisplacement_tangent T hT m H K hK hH hsmall L hL Y s)
  have hw := initialMomentum_weak T hT Q Q₁ H hd m hm u
    (endpointDerivative_weak T hT m H K hK hH hsmall L Y)
  exact ⟨initialCoordinates_hasDerivWithinAt T hT Q Q₁ c hc hQ H hTpos hd u hw huRange t,
    coordinateVelocityPath_hasDerivWithinAt_generator T hT Q Q₁ Q₂ c hc hQ H
      hTpos hd hd₁ hframe u hw huRange t⟩

end EulerTransverseEndpointEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The coordinate derivative and its continuous history representative for the
actual nonzero-terminal endpoint solution.  The coordinate derivative is the
explicit affine constant minus the same fixed-space variational correction.
Equation (10), already proved for that solution, provides its genuine time
derivative; the bounded H¹ reconstruction recovers the actual history path.
-/

noncomputable section


namespace EulerTransverseEndpointCoordinates

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct EulerTimeH1FrameTransport
  EulerTransverseGramInverse EulerTransverseGramPath EulerTransverseInitialCoordinates
  EulerTransverseInitialInverse EulerTransverseEndpointEnergy EulerTransverseFixedEndpoint
  EulerTransverseEndpointParameter EulerTransverseEndpointDifference
  EulerTransverseEndpointMomentum EulerTransverseMomentumRegularity
  EulerTransverseEndpointVelocity EulerTransverseEndpointEquation
  EulerTransverseForwardInverse EulerTimeH1Reconstruction EulerContinuousTimeIntegral

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖Q t v‖ ^ 2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t v, ⟪H t v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

/-- The actual derivative of the fixed terminal-coordinate solution. -/
def coordinateSlope : U →L[ℝ] TimeLp T U :=
  (constantFieldOperator T hT).comp (T⁻¹ • ContinuousLinearMap.id ℝ U) -
    (zeroTraceDerivatives (U := U) T hT).subtypeL.comp
      (fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall (affineTrial T hT Q Q₁))

theorem coordinateSlope_product (ξ : U) :
    initialProductDerivative T hT Q Q₁
      (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ) =
        fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall
          (affineTrial T hT Q Q₁) ξ := by
  let r := fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall (affineTrial T hT Q Q₁) ξ
  have hr : initialTrace T hT (r : TimeLp T U) = 0 := r.property
  change initialProductDerivative T hT Q Q₁
    (constantFieldOperator T hT (T⁻¹ • ξ) - (r : TimeLp T U)) = _
  rw [map_sub, initialProductDerivative_eq_product_of_trace_zero T hT Q Q₁ _ hr]
  rfl

theorem coordinateSlope_derivative (ξ : U) :
    initialCoordinateDerivative T hT Q Q₁ c hc hQ
      (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall
        (affineTrial T hT Q Q₁) ξ) =
      coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ := by
  rw [← coordinateSlope_product T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ]
  exact initialCoordinateOperator_product T hT Q Q₁ c hc hQ hd _

variable (m : Icc (0 : ℝ) T → E) (hm : ∀ t v, ⟪m t, Q t v⟫_ℝ = 0)
  (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ v : U, Q t v = η)

include hm hRange in
theorem coordinateSlope_physical_derivative (ξ : U) :
    initialCoordinateDerivative T hT Q Q₁ c hc hQ
      (endpointDerivative T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ) =
      coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ := by
  rw [← fixedEndpointDerivative_eq_endpoint T hT Q Q₁ H c hc hQ hd K hK hH hsmall m hm hRange]
  exact coordinateSlope_derivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ

include hm hRange in
theorem coordinateSlope_ae (hTpos : 0 < T) (ξ : U) :
    (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ : ℝ → U) =ᵐ[timeMeasure T]
      coordinateVelocityPath T hT Q Q₁ c hc hQ H
        (endpointDerivative T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ) := by
  rw [← coordinateSlope_physical_derivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall m hm hRange ξ]
  apply coordinateVelocityPath_ae T hT Q Q₁ c hc hQ H hd hTpos
  · exact initialMomentum_weak T hT Q Q₁ H hd m hm _
      (endpointDerivative_weak T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ)
  · intro t
    exact hRange t _ (endpointDisplacement_tangent T hT m H K hK hH hsmall _
      (affineTrial_tangent T hT Q Q₁ hd m hm) ξ t)

/-- The literal right side of equation (10), in Bochner L². -/
def coordinateAcceleration : U →L[ℝ] TimeLp T U :=
  (timeMultiplier T hT (generator T Q Q₁ c hc hQ)).comp
    (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall)

/-- Bounded time reconstruction of the actual coordinate history. -/
def continuousCoordinateVelocity : U →L[ℝ] C(Icc (0 : ℝ) T, U) :=
  (valuePart T hT).comp (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall) +
    (derivativePart T hT).comp (coordinateAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall)

/-- The source history velocity `Q ξ_t` with the fixed terminal coordinate. -/
def historyVelocity : U →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (multiplier Q).comp (continuousCoordinateVelocity T hT Q Q₁ H c hc hQ hd K hK hH hsmall)

section Regularity

variable (Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) (hTpos : 0 < T)
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))

include hm hRange hd₁ hframe hTpos in
theorem coordinateSlope_h1 (ξ : U) :
    let v := coordinateVelocityPath T hT Q Q₁ c hc hQ H
      (endpointDerivative T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ)
    AbsolutelyContinuousOnInterval v 0 T ∧
      (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ : ℝ → U) =ᵐ[timeMeasure T] v ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt v (coordinateAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t) t := by
  dsimp only
  let u := endpointDerivative T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ
  let v := coordinateVelocityPath T hT Q Q₁ c hc hQ H u
  have hv := coordinateVelocityPath_continuous T hT Q Q₁ c hc hQ H u
  let g : C(Icc (0 : ℝ) T, U) := ⟨fun t => generator T Q Q₁ c hc hQ t (v t),
    (generator T Q Q₁ c hc hQ).continuous.clm_apply (hv.comp continuous_subtype_val)⟩
  have hdv (t : Icc (0 : ℝ) T) : HasDerivWithinAt v (g t) (Icc (0 : ℝ) T) t :=
    (endpoint_coordinate_equation T hT Q Q₁ Q₂ c hc hQ H hTpos hd hd₁ hframe
      m hm hRange K hK hH hsmall _ (affineTrial_tangent T hT Q Q₁ hd m hm) ξ t).2
  have hcont : AbsolutelyContinuousOnInterval v 0 T := by
    have hl : LipschitzOnWith ‖g‖₊ v (Icc (0 : ℝ) T) := by
      apply (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := extendPath T hT g)
      · intro t ht
        simpa only [extendPath, projIcc_of_mem hT ht] using hdv ⟨t, ht⟩
      · intro t ht
        exact g.norm_coe_le_norm (projIcc 0 T hT t)
    exact (show LipschitzOnWith ‖g‖₊ v (uIcc (0 : ℝ) T) by
      simpa only [uIcc_of_le hT] using hl).absolutelyContinuousOnInterval
  have hae := coordinateSlope_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall m hm hRange hTpos ξ
  refine ⟨hcont, hae, ?_⟩
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem, hae, timeMultiplier_ae T hT (generator T Q Q₁ c hc hQ)
    (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ)] with t ht hs ha
  have hti : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  change HasDerivAt v (timeMultiplier T hT (generator T Q Q₁ c hc hQ)
    (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ) t) t
  rw [ha, hs]
  have hdt := (hdv ⟨t, hti⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  change HasDerivAt v (generator T Q Q₁ c hc hQ ⟨t, hti⟩ (v t)) t at hdt
  simpa only [extendPath, projIcc_of_mem hT hti] using hdt

include hm hRange hd₁ hframe hTpos in
/-- The bounded reconstruction is the actual classical coordinate velocity at
every time, so the history estimates concern the primary solution itself. -/
theorem continuousCoordinateVelocity_eq (ξ : U) (t : Icc (0 : ℝ) T) :
    continuousCoordinateVelocity T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t =
      coordinateVelocityPath T hT Q Q₁ c hc hQ H
        (endpointDerivative T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ) t := by
  have hreg := coordinateSlope_h1 T hT Q Q₁ H c hc hQ hd K hK hH hsmall
    m hm hRange Q₂ hTpos hd₁ hframe ξ
  exact reconstruction_eq_path T hTpos _ _ _ hreg.1 hreg.2.1 hreg.2.2 t

include hm hRange hd₁ hframe hTpos in
theorem historyVelocity_eq (ξ : U) (t : Icc (0 : ℝ) T) :
    historyVelocity T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t =
      Q t (coordinateVelocityPath T hT Q Q₁ c hc hQ H
        (endpointDerivative T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ) t) := by
  change Q t (continuousCoordinateVelocity T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t) = _
  rw [continuousCoordinateVelocity_eq T hT Q Q₁ H c hc hQ hd K hK hH hsmall
    m hm hRange Q₂ hTpos hd₁ hframe]

end Regularity

end EulerTransverseEndpointCoordinates
end
end EulerChunkUnit


