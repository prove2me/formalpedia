-- Prove2me | Definitions.hex_45.hex_15.Def_EulerChunk3641_017eb
-- name    : EulerChunk3641_017eb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:24:25.500641+00:00
-- url     : https://prove2.me/theorems/45152efa-6519-50cb-aa67-22dcb29d7c30
-- title:
--   EulerChunk3641_017eb
-- statement:
--   EulerChunk3641_017eb is a chunk of the Euler development, importing only the published server module Def_EulerChunk3641_017ea. It gives the next unit of the Euler packet development in canonical order idx113. $$\mathrm{section\ EulerChunkUnit}$$ The unit's statements are preserved verbatim from the canonical chunk. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017ea (job 71995399 PUBLISHED run453); body verbatim from canonical chunk_017eb modulo imports, all 110 canonical imports stripped including trailing 017ea line; scoped *_path := rfl / Field.congr hog grep zero; maxHeartbeats absent.

import Definitions.hex_d5.hex_d6.Def_EulerChunk3641_017ea
section EulerChunkUnit

/-! The literal terminal wave yields the actual finite packet, its small normal
drift, and its exponentially small residual.  Primary bounds and the primary
equation are supplied by the construction itself. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerParameterWordGevrey EulerPacketCoarseMajorant

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

def initializedPacketField (N : ℕ) (κ : ℝ) :=
  joinedPacketPullbackField period M D hTime τ hτ hτT B
    (joinedTerminalPrimary period M D τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimaryWitness period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs)) N κ

def initializedResidualField (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (κ : ℝ) (hκ : κ ≠ 0) :=
  joinedResidualField period M D hTime τ hτ hτT B
    (EulerTransversePacketPrimary.vector τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (EulerTransversePacketPrimary.scalar τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimaryWitness period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (fun t => joinedTerminalPrimary_pressure_smooth period M D τ hτ hτT B
      (initialData D δ hδ (α • ξ) hs) t.val)
    (joinedTerminalPrimary_tangent period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimary_equation period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    Cagree N hN κ hκ

variable
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (H : EulerTransversePacketPrimary.Budget L)
  (NB : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (W : EulerTransversePacketJoin.Budget.GradeGuards (P := period) L NB)
  (LM : EulerMeanPacketProvider.Budget M 6 L.R)
  (WM : EulerMeanPacketProvider.Budget.GradeGuards LM)
  (BC : CoefficientBudget (joinedSourceCoefficientData period M D τ hτ hτT B hTime))
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ L.R) (hcost : BC.termCost ≤ L.R)
  (hδ1 : δ ≤ 1) (hα : 0 < α) (hR : wordRadius (Fin 4) δ ≤ L.R)
  (WP : EulerTransversePacketPrimary.Budget.GradeGuards (P := period) H NB (wordCost (Fin 4) 6 δ*‖ξ‖))
  (S : Scales (Icc (0 : ℝ) M.T))
  (hgrowth : timeProfileChange S.growth hTime=α • L.fullProfile)

include H NB W LM WM BC hRc hcost hδ1 hα hR WP hgrowth

theorem initializedPacket_normalized_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    ((initializedPacketField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹).smul k).WordBound
      6 (4*L.R) (BC.multiplierCost*(fixedVelocityGradeCost L.R S.H0 1+
        fixedVelocityGradeCost L.R S.H0 2+1)) 0 :=
  joinedPacket_normalized_bound period M D hTime τ hτ hτT B L NB W LM WM BC hRc hcost S α hα hgrowth
    (joinedTerminalPrimary period M D τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimaryWitness period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimary_budget M D hTime τ hτ hτT B L H NB δ hδ hδ1 ξ hs α hα hR WP S hgrowth)
    rfl (joinedTerminalPrimary_tangent period M D hTime τ hτ hτT B
      (initialData D δ hδ (α • ξ) hs)) N hN k hk hbase

theorem initializedPacket_normal_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    (((initializedPacketField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹).smul k).map
      (normalComponentMap D.m₀)).WordBound 6 (4*L.R)
        (BC.multiplierCost*(fixedVelocityGradeCost L.R S.H0 2+2)/k) 0 :=
  joinedPacket_normal_bound period M D hTime τ hτ hτT B L NB W LM WM BC hRc hcost S α hα hgrowth
    (joinedTerminalPrimary period M D τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimaryWitness period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimary_budget M D hTime τ hτ hτT B L H NB δ hδ hδ1 ξ hs α hα hR WP S hgrowth)
    rfl (joinedTerminalPrimary_tangent period M D hTime τ hτ hτT B
      (initialData D δ hδ (α • ξ) hs)) N hN k hk hbase

theorem initializedResidual_normalized_bound (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k X : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ))
    (hcoef : BC.multiplierCost ≤ k^(1/100 : ℝ)) (hX : 6 ≤ X) (hNX : X-1 ≤ (N : ℝ)) :
    (((joinedSourceCoefficientData period M D τ hτ hτT B hTime).inverse.multiply
      (initializedResidualField M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k⁻¹
        (inv_ne_zero (by linarith)))).smul k).WordBound
          6 (4*L.R) (Real.exp (-(7/10)*X*Real.log k)) 0 :=
  joinedResidual_normalized_bound period M D hTime τ hτ hτT B L NB W LM WM BC hRc hcost S α hα hgrowth
    (EulerTransversePacketPrimary.vector τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (EulerTransversePacketPrimary.scalar τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimaryWitness period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimary_budget M D hTime τ hτ hτT B L H NB δ hδ hδ1 ξ hs α hα hR WP S hgrowth)
    (fun t => joinedTerminalPrimary_pressure_smooth period M D τ hτ hτT B
      (initialData D δ hδ (α • ξ) hs) t.val)
    (joinedTerminalPrimary_tangent period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimary_equation period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    Cagree N hN k X hk hbase hcoef hX hNX

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! Positivity and the literal inverse identity for the pressure metric.
Both follow from the prescribed deformation and its two-sided inverse. -/

noncomputable section

namespace EulerPacketCorrectionCoefficients

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace

theorem norm_sq_lower_of_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (b : ℝ) (hb : 0 < b)
    (hBA : ∀ v, B (A v) = v) (hB : ‖B‖ ≤ b) (v : E) :
    b⁻¹^2*‖v‖^2 ≤ ‖A v‖^2 := by
  have hn : ‖v‖ ≤ b*‖A v‖ := by
    calc
      ‖v‖ = ‖B (A v)‖ := by rw [hBA]
      _ ≤ ‖B‖*‖A v‖ := B.le_opNorm _
      _ ≤ b*‖A v‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have hd : b⁻¹*‖v‖ ≤ ‖A v‖ := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hb).2 (by simpa only [mul_comm] using hn)
  have hs := (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hb.le) (norm_nonneg _))
    (norm_nonneg (A v))).2 hd
  simpa only [mul_pow] using hs

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U)

theorem frame_adjoint_inverse (t : Icc (0 : ℝ) D.T) (x v : Space) :
    (D.F.field t x).adjoint ((D.FInv.field t x).adjoint v) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left,adjoint_inner_left,D.inverse_left]

theorem inverse_adjoint_frame (t : Icc (0 : ℝ) D.T) (x v : Space) :
    (D.FInv.field t x).adjoint ((D.F.field t x).adjoint v) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left,adjoint_inner_left,D.inverse_right]

theorem metric_inner (t : Icc (0 : ℝ) D.T) (x v w : Space) :
    ⟪(metricCoefficient D).path t x v,w⟫_ℝ =
      ⟪(D.FInv.field t x).adjoint v,(D.FInv.field t x).adjoint w⟫_ℝ := by
  change ⟪D.FInv.field t x ((D.FInv.field t x).adjoint v),w⟫_ℝ = _
  rw [← adjoint_inner_right]

theorem inverseMetric_inner (t : Icc (0 : ℝ) D.T) (x v w : Space) :
    ⟪(inverseMetricCoefficient D).path t x v,w⟫_ℝ =
      ⟪D.F.field t x v,D.F.field t x w⟫_ℝ := by
  change ⟪(D.F.field t x).adjoint (D.F.field t x v),w⟫_ℝ = _
  rw [adjoint_inner_left]

theorem metric_coercive (t : Icc (0 : ℝ) D.T) (x v : Space) :
    D.normalLower*‖v‖^2 ≤ ⟪(metricCoefficient D).path t x v,v⟫_ℝ := by
  rw [metric_inner,real_inner_self_eq_norm_sq]
  exact norm_sq_lower_of_inverse (D.FInv.field t x).adjoint (D.F.field t x).adjoint
    D.frameBound D.frameBound_pos (frame_adjoint_inverse D t x)
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using D.frame_norm t x) v

theorem inverseMetric_coercive (t : Icc (0 : ℝ) D.T) (x v : Space) :
    D.frameLower*‖v‖^2 ≤ ⟪(inverseMetricCoefficient D).path t x v,v⟫_ℝ := by
  rw [inverseMetric_inner,real_inner_self_eq_norm_sq]
  exact norm_sq_lower_of_inverse (D.F.field t x) (D.FInv.field t x)
    D.inverseBound D.inverseBound_pos (D.inverse_left t x) (D.inverse_norm t x) v

theorem inverseMetric_inverse (t : Icc (0 : ℝ) D.T) (x v : Space) :
    (inverseMetricCoefficient D).path t x ((metricCoefficient D).path t x v) = v := by
  change (D.F.field t x).adjoint
    (D.F.field t x (D.FInv.field t x ((D.FInv.field t x).adjoint v))) = v
  rw [D.inverse_right,frame_adjoint_inverse]

theorem metric_inverseMetric (t : Icc (0 : ℝ) D.T) (x v : Space) :
    (metricCoefficient D).path t x ((inverseMetricCoefficient D).path t x v) = v := by
  change D.FInv.field t x
    ((D.FInv.field t x).adjoint ((D.F.field t x).adjoint (D.F.field t x v))) = v
  rw [inverse_adjoint_frame,D.inverse_left]

theorem metric_symmetric (t : Icc (0 : ℝ) D.T) (x v w : Space) :
    ⟪(metricCoefficient D).path t x v,w⟫_ℝ =
      ⟪v,(metricCoefficient D).path t x w⟫_ℝ := by
  calc
    _ = ⟪(D.FInv.field t x).adjoint v,(D.FInv.field t x).adjoint w⟫_ℝ :=
      metric_inner D t x v w
    _ = ⟪(D.FInv.field t x).adjoint w,(D.FInv.field t x).adjoint v⟫_ℝ :=
      real_inner_comm _ _
    _ = ⟪(metricCoefficient D).path t x w,v⟫_ℝ := (metric_inner D t x w v).symm
    _ = _ := real_inner_comm _ _

theorem inverseMetric_symmetric (t : Icc (0 : ℝ) D.T) (x v w : Space) :
    ⟪(inverseMetricCoefficient D).path t x v,w⟫_ℝ =
      ⟪v,(inverseMetricCoefficient D).path t x w⟫_ℝ := by
  calc
    _ = ⟪D.F.field t x v,D.F.field t x w⟫_ℝ := inverseMetric_inner D t x v w
    _ = ⟪D.F.field t x w,D.F.field t x v⟫_ℝ := real_inner_comm _ _
    _ = ⟪(inverseMetricCoefficient D).path t x w,v⟫_ℝ :=
      (inverseMetric_inner D t x w v).symm
    _ = _ := real_inner_comm _ _

variable (P : ℝ) [Fact (0 < P)]

theorem metricTower_coercive (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) (v : Space) :
    D.normalLower*‖v‖^2 ≤ ⟪((metricTower D P).coefficient t).coefficient x v,v⟫_ℝ :=
  metric_coercive D t x.1 v

theorem inverseMetricTower_inverse (t : Icc (0 : ℝ) D.T)
    (x : LiftDomain P) (v : Space) :
    ((inverseMetricTower D P).coefficient t).coefficient x
      (((metricTower D P).coefficient t).coefficient x v) = v :=
  inverseMetric_inverse D t x.1 v

end EulerPacketCorrectionCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual smooth cylinder paths produced by the packet construction
give coherent continuous Sobolev realizations at every finite order. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSmoothOrbit EulerPacketProfileRecursion EulerVolterraConvolution

variable {P T : ℝ} [Fact (0 < P)] {raw raw_t : VectorField}

/-- No Sobolev realizations are hypothesized: each is constructed from the
genuine mixed translation orbit of the prescribed field. -/
def toFieldTower (G : Field P T raw) : EulerAllOrderCorrectionData.FieldTower P T where
  field := G.path
  realization q := sobolevPath P q G.path G.orbit
  value_eq q t := sobolevPath_value P q G.path G.orbit t

@[simp] theorem toFieldTower_field (G : Field P T raw) : G.toFieldTower.field = G.path := rfl

@[simp] theorem toFieldTower_realization (G : Field P T raw) (q : ℕ) :
    G.toFieldTower.realization q = sobolevPath P q G.path G.orbit := rfl

@[simp] theorem toFieldTower_value (G : Field P T raw) (q : ℕ) (t : Icc (0 : ℝ) T) :
    value P (G.toFieldTower.realization q t) = G.path t := G.toFieldTower.value_eq q t

/-- The common value has the very same pointwise cylinder representative
as the literal packet field. -/
theorem toFieldTower_value_ae (G : Field P T raw) (q : ℕ) (t : Icc (0 : ℝ) T) :
    (value P (G.toFieldTower.realization q t) : LiftDomain P → Space) =ᵐ[liftMeasure P]
      pointField P G.path G.orbit t := by
  rw [G.toFieldTower_value]
  exact pointField_ae P G.path G.orbit t

/-- Genuine time derivatives lift simultaneously to all finite Sobolev
orders, including the one-sided derivatives at the interval endpoints. -/
theorem toFieldTower_hasDerivWithinAt (G : Field P T raw) (H : Field P T raw_t)
    (hT : 0 ≤ T) (hd : TimeDerivative hT G H) (q : ℕ) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (G.toFieldTower.realization q))
      (H.toFieldTower.realization q t) (Icc (0 : ℝ) T) t :=
  sobolevPath_hasDerivWithinAt P T hT G.path H.path G.orbit H.orbit hd q t

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual all-order correction data from the source deformation and two
prescribed packet fields. No correction solution or energy budget is assumed. -/

noncomputable section

namespace EulerPacketCorrectionCoefficients

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketCylinderField
  EulerAllOrderCorrectionData EulerLiftedGradientSpace EulerPacketProfileRecursion

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]

def correctionData (κ : ℝ) (hκ : |κ| ≤ 1)
    (approximation residual : FieldTower P D.T) : Data P D.T where
  κ := κ
  direction := D.m₀
  scale_bound := hκ
  direction_bound := D.m₀_unit.le
  metric := metricTower D P
  metric_continuous := metricTower_continuous D P
  coercivity := D.normalLower
  coercivity_pos := D.normalLower_pos
  metric_pos := metricTower_coercive D P
  linear := linearTower D P
  quadratic := quadraticTower D P κ
  approximation := approximation
  residual := residual

def correctionDataOfFields (κ : ℝ) (hκ : |κ| ≤ 1)
    {z r : VectorField} (Z : Field P D.T z) (G : Field P D.T r) : Data P D.T :=
  correctionData D P κ hκ Z.toFieldTower G.toFieldTower

@[simp] theorem correctionDataOfFields_approximation (κ : ℝ) (hκ : |κ| ≤ 1)
    {z r : VectorField} (Z : Field P D.T z) (G : Field P D.T r) :
    (correctionDataOfFields D P κ hκ Z G).approximation.field = Z.path := rfl

@[simp] theorem correctionDataOfFields_residual (κ : ℝ) (hκ : |κ| ≤ 1)
    {z r : VectorField} (Z : Field P D.T z) (G : Field P D.T r) :
    (correctionDataOfFields D P κ hκ Z G).residual.field = G.path := rfl

@[simp] theorem correctionData_metric (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    (((correctionData D P κ hκ Z G).metric).coefficient t).coefficient x =
      (D.FInv.field t x.1).comp (D.FInv.field t x.1).adjoint := rfl

@[simp] theorem correctionData_linear (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    (((correctionData D P κ hκ Z G).linear).coefficient t).coefficient x =
      (2 : ℝ) • (D.FInv.field t x.1).comp (D.F₁.field t x.1) := rfl

theorem correctionData_quadratic (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (i : Fin 3) (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    (((correctionData D P κ hκ Z G).quadratic i).coefficient t).coefficient x =
      κ • (D.FInv.field t x.1).comp
        (fderiv ℝ (D.F.field t : Space → Space →L[ℝ] Space) x.1
          (EuclideanSpace.single i 1)) :=
  quadraticTower_apply D P κ i t x

end EulerPacketCorrectionCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! Fixed source costs for the normalized packet and its smaller transport drift. -/

noncomputable section

namespace EulerPacketCorrectionConstants

open EulerPacketCylinderField

def velocity (R H C : ℝ) : ℝ :=
  C*(fixedVelocityGradeCost R H 1+fixedVelocityGradeCost R H 2+1)

def normal (R H C : ℝ) : ℝ := C*(fixedVelocityGradeCost R H 2+2)

def drift (R H C : ℝ) : ℝ := 2*(3*velocity R H C+normal R H C)

theorem velocity_nonneg (R H C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    0 ≤ velocity R H C := by
  have h₁ := fixedVelocityGradeCost_nonneg R H hR 1
  have h₂ := fixedVelocityGradeCost_nonneg R H hR 2
  unfold velocity
  positivity

theorem normal_nonneg (R H C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    0 ≤ normal R H C := by
  have h₂ := fixedVelocityGradeCost_nonneg R H hR 2
  unfold normal
  positivity

theorem drift_nonneg (R H C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    0 ≤ drift R H C := by
  have hv := velocity_nonneg R H C hR hC
  have hn := normal_nonneg R H C hR hC
  unfold drift
  positivity

theorem drift_div_frequency (R H C k : ℝ) (hk : 0 < k) :
    2*(3*|k⁻¹| * velocity R H C+normal R H C/k) = drift R H C/k := by
  rw [abs_of_pos (inv_pos.mpr hk)]
  unfold drift
  ring

end EulerPacketCorrectionConstants
end
end EulerChunkUnit

section EulerChunkUnit

/-! The fully initialized finite packet supplies the actual all-order data
of the correction equation, with its derived word estimates. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerParameterWordGevrey EulerPacketCoarseMajorant EulerPacketCorrectionConstants

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

def initializedNormalizedField (N : ℕ) (k : ℝ) :=
  ((initializedPacketField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹).smul k).changeTime hTime

def initializedNormalizedResidualField (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :=
  (((joinedSourceCoefficientData period M D τ hτ hτT B hTime).inverse.multiply
    (initializedResidualField M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k⁻¹
      (inv_ne_zero (by linarith)))).smul k).changeTime hTime

def initializedCorrectionData (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    EulerAllOrderCorrectionData.Data period D.T :=
  EulerPacketCorrectionCoefficients.correctionDataOfFields D period k⁻¹
    (by rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < k))]
        exact inv_le_one_of_one_le₀ (by linarith))
    (initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α N k)
    (initializedNormalizedResidualField M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk)

variable
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (H : EulerTransversePacketPrimary.Budget L)
  (NB : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (W : EulerTransversePacketJoin.Budget.GradeGuards (P := period) L NB)
  (LM : EulerMeanPacketProvider.Budget M 6 L.R)
  (WM : EulerMeanPacketProvider.Budget.GradeGuards LM)
  (BC : CoefficientBudget (joinedSourceCoefficientData period M D τ hτ hτT B hTime))
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ L.R) (hcost : BC.termCost ≤ L.R)
  (hδ1 : δ ≤ 1) (hα : 0 < α) (hR : wordRadius (Fin 4) δ ≤ L.R)
  (WP : EulerTransversePacketPrimary.Budget.GradeGuards (P := period) H NB (wordCost (Fin 4) 6 δ*‖ξ‖))
  (S : Scales (Icc (0 : ℝ) M.T))
  (hgrowth : timeProfileChange S.growth hTime=α • L.fullProfile)

include H NB W LM WM BC hRc hcost hδ1 hα hR WP hgrowth

theorem initializedNormalizedField_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    (initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α N k).WordBound
      6 (4*L.R) (velocity L.R S.H0 BC.multiplierCost) 0 :=
  (initializedPacket_normalized_bound M D hTime τ hτ hτT B δ hδ ξ hs α L H NB W LM WM BC
    hRc hcost hδ1 hα hR WP S hgrowth N hN k hk hbase).changeTime hTime

theorem initializedNormalizedField_normal_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    ((initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α N k).map
      (normalComponentMap D.m₀)).WordBound 6 (4*L.R) (normal L.R S.H0 BC.multiplierCost/k) 0 := by
  have hh := (initializedPacket_normal_bound M D hTime τ hτ hτT B δ hδ ξ hs α L H NB W LM WM BC
    hRc hcost hδ1 hα hR WP S hgrowth N hN k hk hbase).changeTime hTime
  exact hh.of_raw_eq _ (fun _ _ _ => rfl)

theorem initializedNormalizedResidualField_bound (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k X : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ))
    (hcoef : BC.multiplierCost ≤ k^(1/100 : ℝ)) (hX : 6 ≤ X) (hNX : X-1 ≤ (N : ℝ)) :
    (initializedNormalizedResidualField M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).WordBound
      6 (4*L.R) (Real.exp (-(7/10)*X*Real.log k)) 0 :=
  (initializedResidual_normalized_bound M D hTime τ hτ hτT B δ hδ ξ hs α L H NB W LM WM BC
    hRc hcost hδ1 hα hR WP S hgrowth Cagree N hN k X hk hbase hcoef hX hNX).changeTime hTime

end EulerPacketTerminalDatum
end
end EulerChunkUnit


