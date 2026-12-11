-- Prove2me | Definitions.hex_77.hex_3c.Def_EulerChunk3641_017fa
-- name    : EulerChunk3641_017fa
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:32:05.50491+00:00
-- url     : https://prove2.me/theorems/773cc233-0cd4-5f55-98d9-77bb5e37864f
-- title:
--   EulerChunk3641_017fa
-- statement:
--   EulerChunk3641_017fa is a chunk of the Euler development, importing only the published server module Def_EulerChunk3641_017eb. It gives the next unit of the Euler packet development in canonical order idx114. $$\mathrm{section\ EulerChunkUnit}$$ The unit statements are preserved verbatim from the canonical chunk. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017eb (job 01451b9b PUBLISHED run455, tid 45152efa, server sha a0395e47); body verbatim from canonical chunk_017fa modulo imports, all 111 canonical imports stripped including trailing 017eb/017ba/017bb lines; scoped *_path := rfl / Field.congr hog grep zero; maxHeartbeats absent; universe-annotation zero.

import Definitions.hex_45.hex_15.Def_EulerChunk3641_017eb

section EulerChunkUnit

/-! The actual coordinate residual identity in every finite Sobolev space.
This discharges the approximation equation, using the source coefficients
and the genuine packet Fields rather than an assumed residual equation. -/

noncomputable section

namespace EulerPacketCoordinates

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerPacketPointJets EulerPacketProfileRecursion EulerPacketCylinderField
  EulerPacketCorrectionCoefficients EulerTransversePacketProvider
  EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerCylinderSmoothOrbit EulerLpCylinderRectangular EulerSobolevCoefficientPressure
  EulerSobolevTransport EulerCorrectionOperators EulerCorrectionResidualCancellation
  EulerVolterraConvolution EulerMetricTransport EulerLiftedWeakDerivative EulerLpCylinderTranslation
open scoped ContDiff

private local instance : NormedAddCommGroup Space := inferInstance
private local instance : NormedSpace ℝ Space := inferInstance

variable {P : ℝ} [Fact (0 < P)]

private theorem coefficient_value_ae {T : ℝ} {a : Domain → Space →L[ℝ] Space}
    (A : MatrixCoefficient T a) (q : ℕ) (t : Icc (0 : ℝ) T)
    (u : SobolevSpace P q) (f : LiftDomain P → Space)
    (hu : (value P u : LiftDomain P → Space) =ᵐ[liftMeasure P] f) :
    (value P (coefficientSobolevOperator P ((A.toCoefficientTower P).jet q t) u) :
      LiftDomain P → Space) =ᵐ[liftMeasure P] fun x => A.path t x.1 (f x) := by
  rw [MatrixCoefficient.toCoefficientTower_sobolev_value P A q t u]
  filter_upwards [EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (A.path t))
    (value P u),hu] with x hA hf
  exact hA.trans (congrArg (A.path t x.1) hf)

private theorem transport_value_ae {T : ℝ} {z : VectorField}
    (Z : Field P T z) (κ : ℝ) (m : Space) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    (value P (transportBilinear P hq (velocityComponents κ m)
      (velocityComponents_norm κ m hκ hm)
      (Z.toFieldTower.realization (q+1) t) (Z.toFieldTower.realization (q+1) t)) :
        LiftDomain P → Space) =ᵐ[liftMeasure P] fun x =>
      fieldFDeriv P (pointField P Z.path Z.orbit t) x
        (transportDirection κ m (pointField P Z.path Z.orbit t x)) := by
  have h := transportBilinear_ae P hq (velocityComponents κ m)
    (velocityComponents_norm κ m hκ hm) _ _ _ _
    (Z.toFieldTower_value_ae (q+1) t) (Z.toFieldTower_value_ae (q+1) t)
    (pointField_smooth P Z.path Z.orbit t)
  filter_upwards [h] with x hx
  rw [hx,← velocityComponents_direction κ m]
  change (∑ i : Fin 4, velocityComponents κ m i (pointField P Z.path Z.orbit t x) •
      fieldFDeriv P (pointField P Z.path Z.orbit t) x (standardDirection i)) = _
  rw [map_sum]
  simp only [map_smul]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U)

def normalizedResidual (k : ℝ) (W : VectorField) (p : ScalarField) (z : Domain) : Space :=
  k • rawInverse D z (slicedMomentumResidual (Icc (0 : ℝ) D.T) k⁻¹
    (rawInverse D z) (D.strain z) (D.normalField z) W p z)

private theorem nonlinearity_value_ae (κ : ℝ) (hκ : |κ| ≤ 1)
    {z r : VectorField} (Z : Field P D.T z) (R : Field P D.T r)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) D.T) :
    (value P (nonlinearity P ((correctionDataOfFields D P κ hκ Z R).atOrder P q) hq t
      (Z.toFieldTower.realization (q+1) t)) : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => (linearCoefficient D).path t x.1 (pointField P Z.path Z.orbit t x) +
        fieldFDeriv P (pointField P Z.path Z.orbit t) x
          (transportDirection κ D.m₀ (pointField P Z.path Z.orbit t x)) +
        ∑ i : Fin 3, (pointField P Z.path Z.orbit t x) i •
          (quadraticCoefficient D κ i).path t x.1 (pointField P Z.path Z.orbit t x) := by
  let u := Z.toFieldTower.realization (q+1) t
  let a := coefficientSobolevOperator P ((linearTower D P).jet q t) (truncateOperator P q u)
  let b := transportBilinear P hq (velocityComponents κ D.m₀)
    (velocityComponents_norm κ D.m₀ hκ D.m₀_unit.le) u u
  let c := algebraicBilinear P hq
    (fun i => coefficientSobolevOperator P ((quadraticTower D P κ i).jet q t)) u u
  have ha := coefficient_value_ae (linearCoefficient D) q t (truncateOperator P q u)
    (pointField P Z.path Z.orbit t) (by
      simpa only [value_truncateOperator] using Z.toFieldTower_value_ae (q+1) t)
  have hb := transport_value_ae Z κ D.m₀ hκ D.m₀_unit.le q hq t
  have hc := algebraicBilinear_ae P hq (fun i => (quadraticTower D P κ i).coefficient t)
    (fun i => (quadraticTower D P κ i).jet q t) u u _ _
    (Z.toFieldTower_value_ae (q+1) t) (Z.toFieldTower_value_ae (q+1) t)
  change ((valueOperator P q) (a+(b+c)) : LiftDomain P → Space) =ᵐ[liftMeasure P] _
  rw [map_add,map_add]
  filter_upwards [Lp.coeFn_add (value P a) (value P b+value P c),
    Lp.coeFn_add (value P b) (value P c),ha,hb,hc] with x hx hy ha hb hc
  change (value P a + (value P b + value P c)) x = _
  simp only [Pi.add_apply] at hx hy
  change (value P a) x = _ at ha
  change (value P b) x = _ at hb
  change (value P c) x = _ at hc
  rw [hx,hy,ha,hb,hc]
  simp only [add_assoc,quadraticTower,MatrixCoefficient.toCoefficientTower_coefficient]

section Equation

variable (k : ℝ) (hk : k ≠ 0) (hκ : |k⁻¹| ≤ 1)
  {W Wt : VectorField} (G : Field P D.T W) (Gt : Field P D.T Wt)
  (hW : TimeDerivative D.T_pos.le G Gt) (p : ScalarField)
  (R : Field P D.T (normalizedResidual D k W p))
  (Pa : Field P D.T (coordinatePressure D k p))

/-- The data used for cancellation has the literal normalized packet field
and residual. Its coefficients are the original deformation coefficients. -/
def coordinateData : EulerAllOrderCorrectionData.Data P D.T :=
  correctionDataOfFields D P k⁻¹ hκ (coordinateField D G k) R

include hk hW in
theorem sobolev_residual_identity (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) D.T) :
    R.toFieldTower.realization q t =
      (coordinateTimeField D G Gt k).toFieldTower.realization q t +
        nonlinearity P ((coordinateData D k hκ G p R).atOrder P q) hq t
          ((coordinateField D G k).toFieldTower.realization (q+1) t) +
        coefficientSobolevOperator P ((metricTower D P).jet q t)
          (Pa.toFieldTower.realization q t) := by
  let Z := coordinateField D G k
  let Zt := coordinateTimeField D G Gt k
  let A := coordinateData D k hκ G p R
  let N := nonlinearity P (A.atOrder P q) hq t (Z.toFieldTower.realization (q+1) t)
  let Q := coefficientSobolevOperator P ((metricTower D P).jet q t)
    (Pa.toFieldTower.realization q t)
  have hn := nonlinearity_value_ae D k⁻¹ hκ Z R q hq t
  have hp := coefficient_value_ae (metricCoefficient D) q t
    (Pa.toFieldTower.realization q t) (pointField P Pa.path Pa.orbit t)
    (Pa.toFieldTower_value_ae q t)
  apply value_injective P
  change value P (R.toFieldTower.realization q t) =
    (valueOperator P q) (Zt.toFieldTower.realization q t+N+Q)
  rw [map_add,map_add]
  apply Lp.ext
  filter_upwards [R.toFieldTower_value_ae q t,Zt.toFieldTower_value_ae q t,hn,hp,
    Lp.coeFn_add (value P (Zt.toFieldTower.realization q t)) (value P N),
    Lp.coeFn_add (value P (Zt.toFieldTower.realization q t)+value P N) (value P Q)]
    with x hr ht hn hp hs hs'
  change (value P (R.toFieldTower.realization q t)) x =
    (value P (Zt.toFieldTower.realization q t)+value P N+value P Q) x
  simp only [Pi.add_apply] at hs hs'
  change (value P N) x = _ at hn
  change (value P Q) x = _ at hp
  rw [hr,hs',hs,ht,hn,hp]
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective x.2
  have he := normalized_residual D G Gt k hk hW p t x.1 θ
  change normalizedResidual D k W p (t,(x.1,θ)) = _ at he
  rw [R.raw_eq t x.1 θ,Zt.raw_eq t x.1 θ] at he
  simp only [transport,algebraic] at he
  rw [Z.raw_fderiv t x.1 θ,(linearCoefficient D).raw_eq t x.1 θ,
    (metricCoefficient D).raw_eq t x.1 θ,Pa.raw_eq t x.1 θ] at he
  simp only [Z.raw_eq t x.1 θ] at he
  have hquad (i : Fin 3) : rawQuadratic D k⁻¹ i (t,(x.1,θ)) =
      (quadraticCoefficient D k⁻¹ i).path t x.1 :=
    (quadraticCoefficient D k⁻¹ i).raw_eq t x.1 θ
  simp only [hquad,hθ] at he
  simpa only [transportDirection,add_assoc] using he

include hk hW in
/-- The approximation's actual all-order derivative is its literal
residual minus the full nonlinearity and its own actual pressure. -/
theorem approximation_hasDerivWithinAt (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt
      (extendPath D.T D.T_pos.le ((coordinateData D k hκ G p R).approximation.realization q))
      ((coordinateData D k hκ G p R).residual.realization q t -
        nonlinearity P ((coordinateData D k hκ G p R).atOrder P q) hq t
          ((coordinateData D k hκ G p R).approximation.realization (q+1) t) -
        coefficientSobolevOperator P ((coordinateData D k hκ G p R).metric.jet q t)
          (Pa.toFieldTower.realization q t)) (Icc (0 : ℝ) D.T) t := by
  have hd := (coordinateField D G k).toFieldTower_hasDerivWithinAt
    (coordinateTimeField D G Gt k) D.T_pos.le (coordinateField_time D G Gt k hW) q t
  apply hd.congr_deriv
  change (coordinateTimeField D G Gt k).toFieldTower.realization q t =
    R.toFieldTower.realization q t -
      nonlinearity P ((coordinateData D k hκ G p R).atOrder P q) hq t
        ((coordinateField D G k).toFieldTower.realization (q+1) t) -
      coefficientSobolevOperator P ((metricTower D P).jet q t) (Pa.toFieldTower.realization q t)
  rw [sobolev_residual_identity D k hk hκ G Gt hW p R Pa q hq t]
  abel

include hk hW in
theorem approximation_hasDerivAt (q : ℕ) (hq : 6 ≤ q) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    HasDerivAt
      (extendPath D.T D.T_pos.le ((coordinateData D k hκ G p R).approximation.realization q))
      ((coordinateData D k hκ G p R).residual.realization q ⟨t,ht.1.le,ht.2.le⟩ -
        nonlinearity P ((coordinateData D k hκ G p R).atOrder P q) hq ⟨t,ht.1.le,ht.2.le⟩
          ((coordinateData D k hκ G p R).approximation.realization (q+1) ⟨t,ht.1.le,ht.2.le⟩) -
        coefficientSobolevOperator P ((coordinateData D k hκ G p R).metric.jet q ⟨t,ht.1.le,ht.2.le⟩)
          (Pa.toFieldTower.realization q ⟨t,ht.1.le,ht.2.le⟩)) t :=
  (approximation_hasDerivWithinAt D k hk hκ G Gt hW p R Pa q hq
    ⟨t,ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end Equation

end EulerPacketCoordinates
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal initialized packet supplies the all-order approximation
residual identity, including its actual pressure gradient.  Its velocity,
time derivative and residual are the fields already constructed from the
source profiles, not additional approximation hypotheses. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open EulerPacketProfileRecursion

theorem toFieldTower_eq_of_path_eq {P T : ℝ} [Fact (0 < P)]
    {raw raw' : VectorField} (G : Field P T raw) (H : Field P T raw')
    (h : G.path = H.path) : G.toFieldTower = H.toFieldTower := by
  cases G
  cases H
  dsimp only at h
  cases h
  rfl

end EulerPacketCylinderField.Field

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketPointJets
  EulerPacketPressure EulerPacketCoordinates EulerLiftedGradientSpace
  EulerPacketCorrectionCoefficients EulerAllOrderDriftCorrection

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

def initializedVelocity (N : ℕ) (κ : ℝ) : VectorField :=
  fieldSum (N+1) κ (assembledVelocity N (initializedProfiles M D τ hτ hτT B δ hδ ξ hs α))

def initializedVelocityField (N : ℕ) (κ : ℝ) :
    Field period D.T (initializedVelocity M D τ hτ hτT B δ hδ ξ hs α N κ) :=
  (ProfileRegularity.velocityField M.T_pos
    (fun i (_ : i ≤ N) => initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i) κ).changeTime hTime

def initializedVelocityDerivative (N : ℕ) (κ : ℝ) : VectorField :=
  fieldSum (N+1) κ (ProfileRegularity.velocityTimeCoefficients (T := M.T) (N := N)
    (a := initializedProfiles M D τ hτ hτT B δ hδ ξ hs α))

def initializedVelocityDerivativeField (N : ℕ) (κ : ℝ) :
    Field period D.T (initializedVelocityDerivative M D τ hτ hτT B δ hδ ξ hs α N κ) :=
  (ProfileRegularity.velocityDerivativeField M.T_pos
    (fun i (_ : i ≤ N) => initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i) κ).changeTime hTime

theorem initializedVelocityField_time (N : ℕ) (κ : ℝ) :
    TimeDerivative D.T_pos.le
      (initializedVelocityField M D hTime τ hτ hτT B δ hδ ξ hs α N κ)
      (initializedVelocityDerivativeField M D hTime τ hτ hτT B δ hδ ξ hs α N κ) :=
  Field.changeTime_derivative _ _ hTime M.T_pos.le D.T_pos.le
    (ProfileRegularity.velocityField_time M.T_pos
      (fun i (_ : i ≤ N) => initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i) κ)

/-- The pairwise curl construction and the literal velocity sum represent
the same normalized coordinate field. -/
theorem initializedNormalizedField_path_eq (N : ℕ) (k : ℝ) :
    (initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α N k).path =
      (coordinateField D (initializedVelocityField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹) k).path :=
  Field.path_eq_of_raw_eq _ _ (fun _ _ _ => rfl)

theorem initializedNormalizedField_tower_eq (N : ℕ) (k : ℝ) :
    (initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α N k).toFieldTower =
      (coordinateField D (initializedVelocityField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹) k).toFieldTower :=
  Field.toFieldTower_eq_of_path_eq _ _
    (initializedNormalizedField_path_eq M D hTime τ hτ hτT B δ hδ ξ hs α N k)

def initializedCoordinateResidualField (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    Field period D.T (normalizedResidual D k
      (initializedVelocity M D τ hτ hτT B δ hδ ξ hs α N k⁻¹)
      (initializedPressure M D τ hτ hτT B δ hδ ξ hs α N k⁻¹)) :=
  (initializedNormalizedResidualField M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).congr
    (fun t x θ => by
      change k • rawInverse D (t,(x,θ))
          (slicedMomentumResidual (Icc (0 : ℝ) D.T) k⁻¹
            (rawInverse D (t,(x,θ))) (D.strain (t,(x,θ))) (D.normalField (t,(x,θ)))
            (initializedVelocity M D τ hτ hτT B δ hδ ξ hs α N k⁻¹)
            (initializedPressure M D τ hτ hτT B δ hδ ξ hs α N k⁻¹) (t,(x,θ))) =
        k • rawInverse D (t,(x,θ))
          (slicedMomentumResidual (Icc (0 : ℝ) M.T) k⁻¹
            (rawInverse D (t,(x,θ))) (D.strain (t,(x,θ))) (D.normalField (t,(x,θ)))
            (initializedVelocity M D τ hτ hτT B δ hδ ξ hs α N k⁻¹)
            (initializedPressure M D τ hτ hτT B δ hδ ξ hs α N k⁻¹) (t,(x,θ)))
      rw [hTime])

/-- This is the exact initialized correction data used by the quantitative
budget, after identifying the two genuine realizations of its fields. -/
theorem initializedCorrectionData_eq_coordinate (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) (hκ : |k⁻¹| ≤ 1) :
    initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk =
      coordinateData D k hκ
        (initializedVelocityField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹)
        (initializedPressure M D τ hτ hτT B δ hδ ξ hs α N k⁻¹)
        (initializedCoordinateResidualField M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk) := by
  unfold initializedCorrectionData coordinateData correctionDataOfFields
  rw [initializedNormalizedField_tower_eq M D hTime τ hτ hτT B δ hδ ξ hs α N k]
  rfl

/-- The actual finite pressure and every-order residual identity, with no
assumed pressure field, approximation derivative or residual cancellation. -/
def initializedApproximationResidual (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    ApproximationResidual period D.T_pos
      (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk) := by
  have hk0 : k ≠ 0 := by linarith
  have hκ : |k⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < k))]
    exact inv_le_one_of_one_le₀ (by linarith)
  let Pa := initializedCoordinatePressureField M D hTime τ hτ hτT B δ hδ ξ hs α N k hk0
  refine { pressure := Pa.toFieldTower, gradient := ?_, equation := ?_ }
  · intro t
    exact initializedCoordinatePressureField_mem M D hTime τ hτ hτT B δ hδ ξ hs α N k hk0 t
  · intro q hq t ht
    rw [initializedCorrectionData_eq_coordinate M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk hκ]
    exact approximation_hasDerivAt D k hk0 hκ
      (initializedVelocityField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹)
      (initializedVelocityDerivativeField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹)
      (initializedVelocityField_time M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹)
      (initializedPressure M D τ hτ hτT B δ hδ ξ hs α N k⁻¹)
      (initializedCoordinateResidualField M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk)
      Pa q hq t ht

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact identification of the packet's ordered-word blocks with the
genuine Sobolev blocks used in the correction energy. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set Finset EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerCylinderSmoothOrbit EulerPacketProfileRecursion
  EulerParameterWordGevrey EulerLpCylinderTranslation EulerJetProductBounds
  EulerH6Pressure EulerSobolevGevreyOperators EulerSobolevWordBlocks

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

theorem toFieldTower_derivative (G : Field P T raw) (s : ℕ) (i : Fin 4)
    (t : Icc (0 : ℝ) T) :
    derivativeOperator P s i (G.toFieldTower.realization (s+1) t) =
      (G.derivative i).toFieldTower.realization s t := by
  apply value_injective P
  rw [(G.derivative i).toFieldTower_value]
  exact wordPath_eq_sobolev P G.path G.orbit s (fun _ : Fin 1 => i) t

theorem toFieldTower_derivative_path (G : Field P T raw) (s : ℕ) (i : Fin 4) :
    (derivativeOperator P s i).compLeftContinuous ℝ (Icc (0 : ℝ) T)
        (G.toFieldTower.realization (s+1)) = (G.derivative i).toFieldTower.realization s := by
  apply ContinuousMap.ext
  intro t
  exact G.toFieldTower_derivative s i t

theorem toFieldTower_levelNorm_eq (G : Field P T raw) (s n : ℕ) (hn : n ≤ s)
    (t : Icc (0 : ℝ) T) :
    levelNorm P (toJet P (G.toFieldTower.realization s t)) n =
      wordSum standardDirection (fun a : LiftTangent => translate P a (G.path t)) n 0 := by
  rw [levelNorm_eq_words]
  apply sum_congr rfl
  intro w _
  rw [toJet_word P _ hn]
  exact congrArg norm (sobolev_coordinate P s (G.path t)
    (path_evaluation_smooth P G.path G.orbit t) ⟨⟨n,by omega⟩,w⟩)

theorem toFieldTower_blockNorm_eq (G : Field P T raw) (s q n : ℕ) (hn : n+q ≤ s)
    (t : Icc (0 : ℝ) T) :
    blockNorm P (toJet P (G.toFieldTower.realization s t)) q n =
      block standardDirection q (fun a : LiftTangent => translate P a (G.path t)) n 0 := by
  rw [block_eq_sum_levels standardDirection q _ (path_evaluation_smooth P G.path G.orbit t)]
  apply sum_congr rfl
  intro r hr
  exact G.toFieldTower_levelNorm_eq s (n+r) (by have := mem_range.mp hr; omega) t

/-- Time evaluation is contractive for the full ordered-word block. -/
theorem toFieldTower_blockNorm_le (G : Field P T raw) (s q n : ℕ) (hn : n+q ≤ s)
    (t : Icc (0 : ℝ) T) :
    blockNorm P (toJet P (G.toFieldTower.realization s t)) q n ≤
      block standardDirection q (fun a : LiftTangent => pathTranslate P a G.path) n 0 := by
  rw [G.toFieldTower_blockNorm_eq s q n hn t]
  rw [← classicalBlockSize_eq P q (G.path t) (path_evaluation_smooth P G.path G.orbit t) n]
  exact path_classicalBlockSize_le P q G.path G.orbit t n

/-- Summing the four genuine coordinate derivatives spends exactly one
external word; there is no additional dimension factor. -/
theorem toFieldTower_derivative_block_sum_le (G : Field P T raw) (s q n : ℕ)
    (hn : n+q ≤ s) (t : Icc (0 : ℝ) T) :
    (∑ i : Fin 4, blockNorm P
      (toJet P (derivativeOperator P s i (G.toFieldTower.realization (s+1) t))) q n) ≤
      block standardDirection q (fun a : LiftTangent => pathTranslate P a G.path) (n+1) 0 := by
  calc
    _ ≤ ∑ i : Fin 4, block standardDirection q
        (fun a : LiftTangent => pathTranslate P a (G.derivative i).path) n 0 := by
      apply sum_le_sum
      intro i _
      rw [G.toFieldTower_derivative]
      exact (G.derivative i).toFieldTower_blockNorm_le s q n hn t
    _ = _ := by
      rw [block_succ standardDirection q _ G.orbit]
      apply sum_congr rfl
      intro i _
      have he : (fun a : LiftTangent => pathTranslate P a (G.derivative i).path) =
          directional standardDirection (fun a : LiftTangent => pathTranslate P a G.path) i :=
        funext (derivativePath_translation P G.path G.orbit i)
      rw [he]

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact bounded-map naturality of every genuine Sobolev coordinate of
an actual packet field. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolevSpace EulerCylinderSobolev EulerCylinderSmoothOrbit EulerParameterWordGevrey
  EulerLpCylinderTranslation EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

theorem toFieldTower_word_eq (G : Field P T raw) (s n : ℕ) (hn : n ≤ s)
    (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    (toJet P (G.toFieldTower.realization s t)).word w =
      wordDerivative standardDirection (fun a : LiftTangent => translate P a (G.path t)) w 0 := by
  rw [toJet_word P _ hn]
  exact sobolev_coordinate P s (G.path t) (path_evaluation_smooth P G.path G.orbit t)
    ⟨⟨n,by omega⟩,w⟩

theorem toFieldTower_word_map (G : Field P T raw) (L : Space →L[ℝ] Space)
    (s n : ℕ) (hn : n ≤ s) (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    (toJet P ((G.map L).toFieldTower.realization s t)).word w =
      L.compLpL 2 (liftMeasure P) ((toJet P (G.toFieldTower.realization s t)).word w) := by
  rw [(G.map L).toFieldTower_word_eq s n hn w t,G.toFieldTower_word_eq s n hn w t]
  have he : (fun a : LiftTangent => translate P a ((G.map L).path t)) =
      (EulerCylinderConstantMap.map P L) ∘ (fun a : LiftTangent => translate P a (G.path t)) := by
    funext a
    exact (EulerCylinderConstantMap.map_translation P L a (G.path t)).symm
  rw [he]
  exact wordDerivative_comp_clm standardDirection (EulerCylinderConstantMap.map P L)
    (fun a : LiftTangent => translate P a (G.path t))
    (path_evaluation_smooth P G.path G.orbit t) w 0

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual packet word bounds give the finite weighted Sobolev budgets
used by the nonlinear correction, with no change to the spatial radius. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set Finset EulerSmoothLimit EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerPacketProfileRecursion EulerParameterWordGevrey EulerGevrey EulerPacketWeights
  EulerH6Pressure EulerSobolevGevreyOperators EulerPacketTailBound

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}
  {G : Field P T raw} {q d : ℕ} {R A : ℝ}

theorem WordBound.toFieldTower_weightedNorm_le (hG : G.WordBound q R A d)
    (s N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (t : Icc (0 : ℝ) T) :
    weightedNorm P q N ρ (G.toFieldTower.realization s t) ≤
      A*(∑ n ∈ range (N+1), weight ρ n*majorant R d n) := by
  calc
    _ ≤ ∑ n ∈ range (N+1), weight ρ n*(A*majorant R d n) := by
      apply sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left
        ((G.toFieldTower_blockNorm_le s q n (by have := mem_range.mp hn; omega) t).trans (hG n))
        (weight_pos hρ n).le
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      ring

theorem WordBound.toFieldTower_weightedDerivativeNorm_le (hG : G.WordBound q R A d)
    (s N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (t : Icc (0 : ℝ) T) :
    (∑ i : Fin 4, weightedNorm P q N ρ
      (derivativeOperator P s i (G.toFieldTower.realization (s+1) t))) ≤
      A*(∑ n ∈ range (N+1), weight ρ n*majorant R (d+1) n) := by
  have hb (n : ℕ) (hn : n ∈ range (N+1)) :
      (∑ i : Fin 4, blockNorm P
        (toJet P (derivativeOperator P s i (G.toFieldTower.realization (s+1) t))) q n) ≤
        A*majorant R (d+1) n := by
    have h := (G.toFieldTower_derivative_block_sum_le s q n
      (by have := mem_range.mp hn; omega) t).trans (hG (n+1))
    simpa only [majorant, show n+1+d=n+(d+1) by omega] using h
  calc
    _ = ∑ n ∈ range (N+1), weight ρ n*(∑ i : Fin 4, blockNorm P
        (toJet P (derivativeOperator P s i (G.toFieldTower.realization (s+1) t))) q n) := by
      unfold weightedNorm
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ n ∈ range (N+1), weight ρ n*(A*majorant R (d+1) n) :=
      sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hb n hn) (weight_pos hρ n).le)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      ring

theorem weight_majorant_zero (ρ R : ℝ) (n : ℕ) :
    weight ρ n*majorant R 0 n = (ρ*R)^n := by
  unfold weight majorant
  simp only [Nat.add_zero, mul_pow]
  field_simp [factorial_cast_ne_zero n]

theorem weight_majorant_one (ρ R : ℝ) (n : ℕ) :
    weight ρ n*majorant R 1 n = R*((ρ*R)^n*((n+1 : ℕ) : ℝ)^2) := by
  rw [show (1 : ℕ)=0+1 from rfl, majorant_succ_identity]
  simp only [Nat.add_zero]
  calc
    _ = R*((weight ρ n*majorant R 0 n)*((n+1 : ℕ) : ℝ)^2) := by ring
    _ = _ := by rw [weight_majorant_zero]

private theorem half_square_sum_identity (N : ℕ) :
    (∑ n ∈ range N, (1/2 : ℝ)^n*((n+1 : ℕ) : ℝ)^2) +
      (2*(N : ℝ)^2+8*(N : ℝ)+12)*(1/2 : ℝ)^N = 12 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, pow_succ (1/2 : ℝ) N]
    convert ih using 1
    push_cast
    ring

theorem square_geometric_le_twelve (r : ℝ) (hr : 0 ≤ r) (hrhalf : r ≤ 1/2) (N : ℕ) :
    (∑ n ∈ range N, r^n*((n+1 : ℕ) : ℝ)^2) ≤ 12 := by
  have hs : (∑ n ∈ range N, (1/2 : ℝ)^n*((n+1 : ℕ) : ℝ)^2) ≤ 12 := by
    have h := half_square_sum_identity N
    have hp : 0 ≤ (2*(N : ℝ)^2+8*(N : ℝ)+12)*(1/2 : ℝ)^N := by positivity
    linarith only [h, hp]
  exact (sum_le_sum (fun n _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hr hrhalf n) (sq_nonneg _))).trans hs

/-- The unshifted all-order packet estimate yields a cutoff-independent
background or residual budget, with the original word radius R. -/
theorem WordBound.toFieldTower_weightedNorm_le_two (hG : G.WordBound q R A 0)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (s N : ℕ) (hN : N+q ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ*R ≤ 1/2) (t : Icc (0 : ℝ) T) :
    weightedNorm P q N ρ (G.toFieldTower.realization s t) ≤ 2*A := by
  have h := hG.toFieldTower_weightedNorm_le s N hN ρ hρ t
  simp_rw [weight_majorant_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (sum_geometric_le_two (ρ*R) (mul_nonneg hρ.le hR) hsmall (N+1)) hA).trans_eq (by ring))

/-- All four actual derivative budgets together cost 12*A*R, independent
of the cutoff and with no extra alphabet factor. -/
theorem WordBound.toFieldTower_weightedDerivativeNorm_le_twelve (hG : G.WordBound q R A 0)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (s N : ℕ) (hN : N+q ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ*R ≤ 1/2) (t : Icc (0 : ℝ) T) :
    (∑ i : Fin 4, weightedNorm P q N ρ
      (derivativeOperator P s i (G.toFieldTower.realization (s+1) t))) ≤ 12*A*R := by
  have h := hG.toFieldTower_weightedDerivativeNorm_le s N hN ρ hρ t
  simp_rw [show (0+1 : ℕ)=1 from rfl, weight_majorant_one] at h
  rw [← mul_sum] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (square_geometric_le_twelve (ρ*R) (mul_nonneg hρ.le hR) hsmall (N+1)) hR) hA).trans_eq (by ring))

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual four-component transport vector retains the small normal
component separately from its three scaled spatial components. -/

noncomputable section

namespace EulerLiftedVelocitySplit

open MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerMetricTransport EulerSobolevTransport
  EulerFunctionalVelocity EulerVectorCylinder EulerCylinderConstantMap
  EulerCylinderScalarPrimitive EulerPacketCylinderField

def spatialVelocityMap : Space →L[ℝ] EulerSobolev.Domain 4 :=
  velocityMap (Fin.cons 0 (fun i : Fin 3 => coordinate 3 i))

def normalVelocityMap : Space →L[ℝ] EulerSobolev.Domain 4 :=
  (toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).comp scalarProject

theorem spatialVelocityMap_norm : ‖spatialVelocityMap‖ ≤ 3 := by
  apply opNorm_le_bound _ (by norm_num)
  intro z
  calc
    ‖spatialVelocityMap z‖ ≤ ∑ i : Fin 4, ‖spatialVelocityMap z i‖ :=
      EulerSobolevDerivativeNorm.norm_le_sum_coordinates 4 _
    _ = ∑ i : Fin 3, ‖coordinate 3 i z‖ := by
      rw [Fin.sum_univ_succ]
      simp only [spatialVelocityMap,velocityMap_apply,Fin.cons_zero,zero_apply,
        norm_zero,Fin.cons_succ,zero_add]
    _ ≤ ∑ _i : Fin 3, ‖z‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact ((coordinate 3 i).le_opNorm z).trans
        ((mul_le_mul_of_nonneg_right (coordinate_norm_le 3 i) (norm_nonneg z)).trans_eq
          (one_mul _))
    _ = 3*‖z‖ := by simp

theorem normalVelocityMap_norm : ‖normalVelocityMap‖ ≤ 1 := by
  calc
    ‖normalVelocityMap‖ ≤ ‖toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))‖*
        ‖scalarProject‖ := opNorm_comp_le _ _
    _ = 1 := by simp [norm_toSpanSingleton,scalarProject_norm]

theorem velocityMap_split (κ : ℝ) (m : Space) :
    velocityMap (velocityComponents κ m) =
      κ • spatialVelocityMap + normalVelocityMap.comp (normalComponentMap m) := by
  apply ContinuousLinearMap.ext
  intro v
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [velocityMap_apply,velocityComponents,spatialVelocityMap,normalVelocityMap,
      toSpanSingleton_apply]
  · simp [velocityMap_apply,velocityComponents,spatialVelocityMap,normalVelocityMap,
      toSpanSingleton_apply]

variable (P : ℝ) [Fact (0 < P)]

theorem velocityMap_L2_bound (κ : ℝ) (m : Space) (u : LiftL2 P) :
    ‖(velocityMap (velocityComponents κ m)).compLpL 2 (liftMeasure P) u‖ ≤
      3 * |κ| * ‖u‖ + ‖(normalComponentMap m).compLpL 2 (liftMeasure P) u‖ := by
  rw [velocityMap_split,add_compLpL,smul_compLpL,add_apply,smul_apply]
  have he : (normalVelocityMap.comp (normalComponentMap m)).compLpL 2 (liftMeasure P) u =
      normalVelocityMap.compLpL 2 (liftMeasure P)
        ((normalComponentMap m).compLpL 2 (liftMeasure P) u) := by
    exact congrArg (fun L => L u) (map_comp P normalVelocityMap (normalComponentMap m))
  rw [he]
  calc
    _ ≤ |κ| * ‖spatialVelocityMap.compLpL 2 (liftMeasure P) u‖ +
        ‖normalVelocityMap.compLpL 2 (liftMeasure P)
          ((normalComponentMap m).compLpL 2 (liftMeasure P) u)‖ := by
      simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le
        (κ • spatialVelocityMap.compLpL 2 (liftMeasure P) u)
        (normalVelocityMap.compLpL 2 (liftMeasure P)
          ((normalComponentMap m).compLpL 2 (liftMeasure P) u))
    _ ≤ |κ| * (3*‖u‖) + 1*‖(normalComponentMap m).compLpL 2 (liftMeasure P) u‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (((spatialVelocityMap.compLpL 2 (liftMeasure P)).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right
              (spatialVelocityMap.norm_compLpL_le.trans spatialVelocityMap_norm) (norm_nonneg u)))
          (abs_nonneg κ)
      · exact ((normalVelocityMap.compLpL 2 (liftMeasure P)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right
            (normalVelocityMap.norm_compLpL_le.trans normalVelocityMap_norm) (norm_nonneg _))
    _ = _ := by ring

end EulerLiftedVelocitySplit
end
end EulerChunkUnit


