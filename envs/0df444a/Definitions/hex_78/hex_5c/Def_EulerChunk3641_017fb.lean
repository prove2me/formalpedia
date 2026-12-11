-- Prove2me | Definitions.hex_78.hex_5c.Def_EulerChunk3641_017fb
-- name    : EulerChunk3641_017fb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:38:52.467259+00:00
-- url     : https://prove2.me/theorems/785cf744-5af6-51d3-931e-22491e564e18
-- title:
--   EulerChunk3641_017fb
-- statement:
--   EulerChunk3641_017fb is a chunk of the Euler development, importing only the published server module Def_EulerChunk3641_017fa. It gives the next unit of the Euler packet development in canonical order idx115. $$\mathrm{section\ EulerChunkUnit}$$ The unit statements are preserved verbatim from the canonical chunk. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017fa (job 79ccb9cb PUBLISHED run457, tid 773cc233, server sha 5fc4dd44); body verbatim from canonical chunk_017fb modulo imports, all 112 canonical imports stripped including trailing 017eb/017ba/017bb/017fa lines; scoped *_path := rfl / Field.congr hog grep zero; maxHeartbeats absent; universe-annotation zero.

import Definitions.hex_77.hex_3c.Def_EulerChunk3641_017fa

section EulerChunkUnit

/-! The actual small drift budget from the packet's spatial and normal
word bounds, with the same radius and no full-velocity substitution. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set Finset EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSobolevDriftNorm EulerSobolevTransport EulerFunctionalVelocity
  EulerLiftedVelocitySplit EulerPacketProfileRecursion EulerPacketWeights
  EulerSobolevGevreyOperators EulerJetProductBounds EulerH6Pressure

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

theorem toFieldTower_driftLevel_le (G : Field P T raw) (κ : ℝ) (m : Space)
    (s n : ℕ) (hn : n ≤ s) (t : Icc (0 : ℝ) T) :
    driftLevelNorm P n (velocityMap (velocityComponents κ m)) (G.toFieldTower.realization s t) ≤
      3 * |κ| * levelNorm P (toJet P (G.toFieldTower.realization s t)) n +
        levelNorm P (toJet P ((G.map (normalComponentMap m)).toFieldTower.realization s t)) n := by
  rw [levelNorm_eq_words,levelNorm_eq_words,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [G.toFieldTower_word_map (normalComponentMap m) s n hn w t]
  exact velocityMap_L2_bound P κ m ((toJet P (G.toFieldTower.realization s t)).word w)

theorem toFieldTower_driftBlock_le (G : Field P T raw) (κ : ℝ) (m : Space)
    (s q n : ℕ) (hn : n+q ≤ s) (t : Icc (0 : ℝ) T) :
    driftBlockNorm P q n (velocityMap (velocityComponents κ m)) (G.toFieldTower.realization s t) ≤
      3 * |κ| * blockNorm P (toJet P (G.toFieldTower.realization s t)) q n +
        blockNorm P (toJet P ((G.map (normalComponentMap m)).toFieldTower.realization s t)) q n := by
  unfold driftBlockNorm blockNorm
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  exact G.toFieldTower_driftLevel_le κ m s (n+r) (by have := mem_range.mp hr; omega) t

theorem toFieldTower_weightedDrift_le (G : Field P T raw) (κ : ℝ) (m : Space)
    (s q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (t : Icc (0 : ℝ) T) :
    weightedDriftNorm P q N ρ (velocityMap (velocityComponents κ m))
        (G.toFieldTower.realization s t) ≤
      3 * |κ| * weightedNorm P q N ρ (G.toFieldTower.realization s t) +
        weightedNorm P q N ρ ((G.map (normalComponentMap m)).toFieldTower.realization s t) := by
  unfold weightedDriftNorm weightedNorm
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have h := mul_le_mul_of_nonneg_left
    (G.toFieldTower_driftBlock_le κ m s q n (by have := mem_range.mp hn; omega) t)
    (weight_pos hρ n).le
  exact h.trans_eq (by ring)

/-- Separate word estimates for the full normalized vector and its actual
normal component give exactly the small transport budget needed by the
drift-preserving correction theorem. -/
theorem WordBound.toFieldTower_weightedDrift_le_two
    {G : Field P T raw} {q : ℕ} {R A₀ A₁ : ℝ}
    (hG : G.WordBound q R A₀ 0) (κ : ℝ) (m : Space)
    (hNrm : (G.map (normalComponentMap m)).WordBound q R A₁ 0)
    (hR : 0 ≤ R) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (s N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ*R ≤ 1/2)
    (t : Icc (0 : ℝ) T) :
    weightedDriftNorm P q N ρ (velocityMap (velocityComponents κ m))
      (G.toFieldTower.realization s t) ≤ 2 * (3 * |κ| * A₀ + A₁) := by
  have hz := hG.toFieldTower_weightedNorm_le_two hR hA₀ s N hN ρ hρ hsmall t
  have hn := hNrm.toFieldTower_weightedNorm_le_two hR hA₁ s N hN ρ hρ hsmall t
  exact (G.toFieldTower_weightedDrift_le κ m s q N hN ρ hρ t).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hz (by positivity)) hn).trans_eq (by ring))

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Cutoff-independent background, derivative, drift and residual budgets
for the actual initialized correction data. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerParameterWordGevrey EulerPacketCoarseMajorant EulerPacketCorrectionConstants
  EulerCylinderSobolevSpace EulerSobolevGevreyOperators EulerSobolevDriftNorm
  EulerFunctionalVelocity EulerSobolevTransport

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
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
  (Cagree : SourceCoefficientAgreement M D)
  (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ))

include H NB W LM WM BC hRc hcost hδ1 hα hR WP hgrowth hbase

theorem initializedCorrection_background (s Q : ℕ) (hQ : Q+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ*(4*L.R) ≤ 1/2) (t : Icc (0 : ℝ) D.T) :
    weightedNorm period 6 Q ρ
      ((initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).approximation.realization s t)
        ≤ 2*velocity L.R S.H0 BC.multiplierCost := by
  have hz := initializedNormalizedField_bound M D hTime τ hτ hτT B δ hδ ξ hs α
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth N hN k hk hbase
  exact hz.toFieldTower_weightedNorm_le_two (by have := L.radius_bounds.1; linarith)
    (velocity_nonneg L.R S.H0 BC.multiplierCost (zero_le_one.trans L.radius_bounds.1)
      BC.multiplierCost_nonneg) s Q hQ ρ hρ hsmall t

theorem initializedCorrection_background_derivative (s Q : ℕ) (hQ : Q+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ*(4*L.R) ≤ 1/2) (t : Icc (0 : ℝ) D.T) :
    (∑ i : Fin 4, weightedNorm period 6 Q ρ (derivativeOperator period s i
      ((initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).approximation.realization (s+1) t)))
        ≤ 12*velocity L.R S.H0 BC.multiplierCost*(4*L.R) := by
  have hz := initializedNormalizedField_bound M D hTime τ hτ hτT B δ hδ ξ hs α
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth N hN k hk hbase
  exact hz.toFieldTower_weightedDerivativeNorm_le_twelve (by have := L.radius_bounds.1; linarith)
    (velocity_nonneg L.R S.H0 BC.multiplierCost (zero_le_one.trans L.radius_bounds.1)
      BC.multiplierCost_nonneg) s Q hQ ρ hρ hsmall t

theorem initializedCorrection_drift (s Q : ℕ) (hQ : Q+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ*(4*L.R) ≤ 1/2) (t : Icc (0 : ℝ) D.T) :
    weightedDriftNorm period 6 Q ρ (velocityMap (velocityComponents k⁻¹ D.m₀))
      ((initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).approximation.realization s t)
        ≤ drift L.R S.H0 BC.multiplierCost/k := by
  have hz := initializedNormalizedField_bound M D hTime τ hτ hτT B δ hδ ξ hs α
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth N hN k hk hbase
  have hn := initializedNormalizedField_normal_bound M D hTime τ hτ hτT B δ hδ ξ hs α
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth N hN k hk hbase
  have hR0 := zero_le_one.trans L.radius_bounds.1
  have hk0 : 0 < k := by linarith
  have hd := hz.toFieldTower_weightedDrift_le_two k⁻¹ D.m₀ hn (by linarith)
    (velocity_nonneg L.R S.H0 BC.multiplierCost hR0 BC.multiplierCost_nonneg)
    (div_nonneg (normal_nonneg L.R S.H0 BC.multiplierCost hR0 BC.multiplierCost_nonneg) hk0.le)
    s Q hQ ρ hρ hsmall t
  exact hd.trans_eq (drift_div_frequency L.R S.H0 BC.multiplierCost k hk0)

theorem initializedCorrection_residual (X : ℝ)
    (hcoef : BC.multiplierCost ≤ k^(1/100 : ℝ)) (hX : 6 ≤ X) (hNX : X-1 ≤ (N : ℝ))
    (s Q : ℕ) (hQ : Q+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (hsmall : ρ*(4*L.R) ≤ 1/2) (t : Icc (0 : ℝ) D.T) :
    weightedNorm period 6 Q ρ
      ((initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).residual.realization s t)
        ≤ 2*Real.exp (-(7/10)*X*Real.log k) := by
  have hr := initializedNormalizedResidualField_bound M D hTime τ hτ hτT B δ hδ ξ hs α
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth Cagree N hN k X hk hbase hcoef hX hNX
  exact hr.toFieldTower_weightedNorm_le_two (by have := L.radius_bounds.1; linarith)
    (Real.exp_pos _).le s Q hQ ρ hρ hsmall t

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! The time derivative of the actual inverse pressure metric, first as
a bounded matrix field and then as its cylinder L² multiplier. -/

noncomputable section

namespace EulerPacketCorrectionCoefficients

open Set ContinuousLinearMap EulerSmoothLimit EulerPacketPointJets
  EulerPacketCylinderField EulerLpCylinderRectangular EulerLiftedGradientSpace
  EulerVolterraConvolution EulerTransverseGramPath EulerMeanCoefficients
open scoped BoundedContinuousFunction

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U)

def rawInverseMetricTime (z : Domain) : Space →L[ℝ] Space :=
  (rawFrameTime D z).adjoint.comp (rawFrame D z) +
    (rawFrame D z).adjoint.comp (rawFrameTime D z)

def inverseMetricTimeCoefficient : MatrixCoefficient D.T (rawInverseMetricTime D) :=
  ((frameTimeCoefficient D).adjoint.comp (frameCoefficient D)).add
    ((frameCoefficient D).adjoint.comp (frameTimeCoefficient D))

@[simp] theorem inverseMetricTimeCoefficient_apply (t : Icc (0 : ℝ) D.T) (x : Space) :
    (inverseMetricTimeCoefficient D).path t x =
      (D.F₁.field t x).adjoint.comp (D.F.field t x) +
        (D.F.field t x).adjoint.comp (D.F₁.field t x) := rfl

theorem inverseMetric_field_hasDerivWithinAt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T)
    (x : Space) :
    HasDerivWithinAt (fun s => extendPath D.T D.T_pos.le (inverseMetricCoefficient D).path s x)
      (extendPath D.T D.T_pos.le (inverseMetricTimeCoefficient D).path t x)
      (Icc (0 : ℝ) D.T) t := by
  have h := hasDerivWithinAt_gram
    (fun s => extendPath D.T D.T_pos.le D.F.field s x)
    (extendPath D.T D.T_pos.le D.F₁.field t x)
    (Icc (0 : ℝ) D.T) t (D.frame_time t ht x)
  have hvalue : (fun s => extendPath D.T D.T_pos.le (inverseMetricCoefficient D).path s x) =
      fun s => (extendPath D.T D.T_pos.le D.F.field s x).adjoint.comp
        (extendPath D.T D.T_pos.le D.F.field s x) := by
    funext s
    exact inverseMetricCoefficient_apply D (projIcc 0 D.T D.T_pos.le s) x
  have hderivative : extendPath D.T D.T_pos.le (inverseMetricTimeCoefficient D).path t x =
      (extendPath D.T D.T_pos.le D.F₁.field t x).adjoint.comp
          (extendPath D.T D.T_pos.le D.F.field t x) +
        (extendPath D.T D.T_pos.le D.F.field t x).adjoint.comp
          (extendPath D.T D.T_pos.le D.F₁.field t x) :=
    inverseMetricTimeCoefficient_apply D (projIcc 0 D.T D.T_pos.le t) x
  rw [hvalue,hderivative]
  exact h

variable (P : ℝ) [Fact (0 < P)]

def inverseMetricDerivativePath : C(Icc (0 : ℝ) D.T,LiftL2 P →L[ℝ] LiftL2 P) :=
  fullPathMap P (inverseMetricTimeCoefficient D).path

theorem inverseMetric_operator_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le
      (fullPathMap P (inverseMetricCoefficient D).path))
      (inverseMetricDerivativePath D P t) (Icc (0 : ℝ) D.T) t :=
  fullPath_hasDerivWithinAt P D.T D.T_pos.le (inverseMetricCoefficient D).path
    (inverseMetricTimeCoefficient D).path (inverseMetric_field_hasDerivWithinAt D) t

theorem inverseMetricDerivativePath_norm (t : Icc (0 : ℝ) D.T) :
    ‖inverseMetricDerivativePath D P t‖ ≤ ‖(inverseMetricTimeCoefficient D).path‖ := by
  exact ((fullOperatorMap (E := Space) (F := Space) P).le_opNorm ((inverseMetricTimeCoefficient D).path t)).trans
    ((mul_le_mul_of_nonneg_right (fullOperatorMap_norm (E := Space) (F := Space) P)
      (norm_nonneg ((inverseMetricTimeCoefficient D).path t))).trans
        (by simpa only [one_mul] using (inverseMetricTimeCoefficient D).path.norm_coe_le_norm t))

end EulerPacketCorrectionCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine inverse-metric budget for the source correction data.
Its time derivative, symmetry, coercivity and inverse identity are proved
from the prescribed deformation; the bounds are finite norms of actual
coefficient paths and their actual first translation derivative. -/

noncomputable section

namespace EulerPacketCorrectionCoefficients

open Set EulerSmoothLimit EulerPacketCylinderField EulerAllOrderCorrectionData
  EulerCorrectionEnergyData EulerRegularizedMetricPaths EulerVolterraConvolution
  EulerLpCylinderRectangular EulerMeanCoefficients EulerLiftedGradientSpace
  EulerPacketProfileRecursion
open scoped BoundedContinuousFunction

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]

theorem inverseMetric_operatorPath_eq :
    metricOperatorPath P D.T (inverseMetricTower D P).coefficient
      (inverseMetricTower_continuous D P) = fullPathMap P (inverseMetricCoefficient D).path := by
  apply ContinuousMap.ext
  intro t
  exact MatrixCoefficient.toCoefficientTower_operator P (inverseMetricCoefficient D) t

theorem inverseMetric_operator_hasDerivAt (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    HasDerivAt (extendPath D.T D.T_pos.le
      (metricOperatorPath P D.T (inverseMetricTower D P).coefficient
        (inverseMetricTower_continuous D P)))
      (extendPath D.T D.T_pos.le (inverseMetricDerivativePath D P) t) t := by
  rw [inverseMetric_operatorPath_eq]
  have h := (inverseMetric_operator_hasDerivWithinAt D P
    ⟨t,⟨ht.1.le,ht.2.le⟩⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  simpa only [extendPath,projIcc_of_mem D.T_pos.le ⟨ht.1.le,ht.2.le⟩] using h

def inverseMetricBound : ℝ := ‖(inverseMetricCoefficient D).path‖

def inverseMetricFirstBound : ℝ :=
  ‖iteratedFDeriv ℝ 1 (translateCoefficientPath (inverseMetricCoefficient D).path) 0‖

def inverseMetricTimeBound : ℝ := ‖(inverseMetricTimeCoefficient D).path‖

theorem inverseMetricBound_le : inverseMetricBound D ≤ ‖D.F.field‖^2 := by
  apply (ContinuousMap.norm_le _ (sq_nonneg ‖D.F.field‖)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (sq_nonneg ‖D.F.field‖)).2
  intro x
  rw [inverseMetricCoefficient_apply]
  have hF : ‖D.F.field t x‖ ≤ ‖D.F.field‖ :=
    ((D.F.field t).norm_coe_le_norm x).trans (D.F.field.norm_coe_le_norm t)
  calc
    _ ≤ ‖(D.F.field t x).adjoint‖*‖D.F.field t x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖D.F.field t x‖*‖D.F.field t x‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ ‖D.F.field‖*‖D.F.field‖ := mul_le_mul hF hF (norm_nonneg _) (norm_nonneg _)
    _ = _ := (pow_two _).symm

theorem inverseMetricTimeBound_le :
    inverseMetricTimeBound D ≤ 2*‖D.F.field‖*‖D.F₁.field‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  rw [inverseMetricTimeCoefficient_apply]
  have hF : ‖D.F.field t x‖ ≤ ‖D.F.field‖ :=
    ((D.F.field t).norm_coe_le_norm x).trans (D.F.field.norm_coe_le_norm t)
  have hF₁ : ‖D.F₁.field t x‖ ≤ ‖D.F₁.field‖ :=
    ((D.F₁.field t).norm_coe_le_norm x).trans (D.F₁.field.norm_coe_le_norm t)
  calc
    _ ≤ ‖(D.F₁.field t x).adjoint.comp (D.F.field t x)‖ +
        ‖(D.F.field t x).adjoint.comp (D.F₁.field t x)‖ := norm_add_le _ _
    _ ≤ ‖(D.F₁.field t x).adjoint‖*‖D.F.field t x‖ +
        ‖(D.F.field t x).adjoint‖*‖D.F₁.field t x‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = ‖D.F₁.field t x‖*‖D.F.field t x‖ + ‖D.F.field t x‖*‖D.F₁.field t x‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map,ContinuousLinearMap.adjoint.norm_map]
    _ ≤ ‖D.F₁.field‖*‖D.F.field‖ + ‖D.F.field‖*‖D.F₁.field‖ :=
      add_le_add (mul_le_mul hF₁ hF (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul hF hF₁ (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The actual source inverse metric supplies every field of the metric
budget at every finite Sobolev order. -/
def sourceMetricBudget (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (q : ℕ) :
    MetricBudget P D.T D.T_pos.le ((correctionData D P κ hκ Z G).atOrder P (q+1)) where
  metric := (inverseMetricTower D P).coefficient
  continuous := inverseMetricTower_continuous D P
  derivative := inverseMetricDerivativePath D P
  hasDeriv := inverseMetric_operator_hasDerivAt D P
  c := D.inverseBound⁻¹
  c_pos := inv_pos.mpr D.inverseBound_pos
  symmetric t x v w := inverseMetric_symmetric D t x.1 v w
  coercive t x v := inverseMetric_coercive D t x.1 v
  inverse t x v := inverseMetricTower_inverse D P t x v
  bound := inverseMetricBound D
  first := inverseMetricFirstBound D
  time := inverseMetricTimeBound D
  bound_nonneg := norm_nonneg _
  first_nonneg := norm_nonneg _
  time_nonneg := norm_nonneg _
  bound_le t := (inverseMetricCoefficient D).path.norm_coe_le_norm t
  first_le _ := le_rfl
  time_le t := inverseMetricDerivativePath_norm D P t

def sourceMetricBudgetOfFields (κ : ℝ) (hκ : |κ| ≤ 1)
    {z r : VectorField} (Z : Field P D.T z) (G : Field P D.T r) (q : ℕ) :
    MetricBudget P D.T D.T_pos.le
      ((correctionDataOfFields D P κ hκ Z G).atOrder P (q+1)) :=
  sourceMetricBudget D P κ hκ Z.toFieldTower G.toFieldTower q

@[simp] theorem sourceMetricBudget_metric (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (q : ℕ) :
    (sourceMetricBudget D P κ hκ Z G q).metric = (inverseMetricTower D P).coefficient := rfl

@[simp] theorem sourceMetricBudget_derivative (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (q : ℕ) :
    (sourceMetricBudget D P κ hκ Z G q).derivative = inverseMetricDerivativePath D P := rfl

@[simp] theorem sourceMetricBudget_c (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (q : ℕ) :
    (sourceMetricBudget D P κ hκ Z G q).c = D.inverseBound⁻¹ := rfl

theorem sourceMetricBudget_bound_le (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (q : ℕ) :
    (sourceMetricBudget D P κ hκ Z G q).bound ≤ ‖D.F.field‖^2 :=
  inverseMetricBound_le D

theorem sourceMetricBudget_time_le (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (q : ℕ) :
    (sourceMetricBudget D P κ hκ Z G q).time ≤ 2*‖D.F.field‖*‖D.F₁.field‖ :=
  inverseMetricTimeBound_le D

end EulerPacketCorrectionCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! Bounds for the actual composition, scalar multiple and spatial derivative
of packet matrix-coefficient witnesses.  The derivative radius enlargement
occurs only in this fixed coefficient budget. -/

noncomputable section

namespace EulerPacketCylinderField.MatrixCoefficient

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerBoundedFieldCalculus
  EulerPacketPointJets EulerGevrey EulerOperatorGevreyCalculus
open scoped ContDiff BoundedContinuousFunction

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

variable {T : ℝ} {a b : Domain → Space →L[ℝ] Space}

theorem comp_bound (A : MatrixCoefficient T a) (B : MatrixCoefficient T b)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbA : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A.path) x‖ ≤ C*majorant R 0 n)
    (hbB : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath B.path) x‖ ≤ D*majorant R 0 n)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (A.comp B).path) x‖ ≤
      (3*C*D)*majorant R 0 n := by
  have he : translateCoefficientPath (A.comp B).path =
      fun v => pathCompositionMap (translateCoefficientPath A.path v) (translateCoefficientPath B.path v) := by
    funext v
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro y
    rfl
  rw [he]
  exact pathComposition_bound (α := Space) (K := Icc (0 : ℝ) T)
    (U := Space) (E := Space) (F := Space)
    (translateCoefficientPath A.path) (translateCoefficientPath B.path)
    A.orbit B.orbit R C D hR hC hD 0 0 hbA hbB n x

theorem smul_bound (A : MatrixCoefficient T a) (c R C : ℝ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A.path) x‖ ≤ C*majorant R 0 n)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (A.smul c).path) x‖ ≤
      (|c| * C)*majorant R 0 n := by
  have he : translateCoefficientPath (A.smul c).path = c • translateCoefficientPath A.path := by
    funext v
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro y
    rfl
  rw [he,iteratedFDeriv_const_smul_apply (A.orbit.of_le ENat.LEInfty.out).contDiffAt,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg c)).trans_eq (by ring)

theorem spatialDerivative_norm_le (A : MatrixCoefficient T a) (v : Space)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (A.spatialDerivative v).path) x‖ ≤
      ‖v‖*‖iteratedFDeriv ℝ (n+1) (translateCoefficientPath A.path) x‖ := by
  have he : translateCoefficientPath (A.spatialDerivative v).path =
      fun y => fderiv ℝ (translateCoefficientPath A.path) y v :=
    funext (orbitDerivativePath_translation A.path A.orbit v)
  rw [he]
  have h := norm_iteratedFDeriv_clm_apply_const
    (f := fderiv ℝ (translateCoefficientPath A.path)) (c := v) (n := n) (x := x)
    (A.orbit.fderiv_right (m := ∞) (by simp)).contDiffAt ENat.LEInfty.out
  simpa only [norm_iteratedFDeriv_fderiv] using h

theorem spatialDerivative_bound (A : MatrixCoefficient T a) (v : Space) (hv : ‖v‖ ≤ 1)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A.path) x‖ ≤ C*majorant R 0 n)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (A.spatialDerivative v).path) x‖ ≤
      (C*R)*majorant (4*R) 0 n := by
  have h1 := (spatialDerivative_norm_le A v n x).trans
    (mul_le_mul_of_nonneg_left (hb (n+1) x) (norm_nonneg v))
  have h2 : ‖v‖*(C*majorant R 0 (n+1)) ≤ C*majorant R 1 n := by
    simpa only [one_mul,majorant,Nat.add_zero,Nat.zero_add] using
      mul_le_mul_of_nonneg_right hv (mul_nonneg hC (majorant_nonneg R hR 0 (n+1)))
  exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left
    (majorant_one_le_radius_four R hR n) hC).trans_eq (by ring))

theorem bound_mono_radius (A : MatrixCoefficient T a) (R S C : ℝ)
    (hR : 0 ≤ R) (hRS : R ≤ S) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A.path) x‖ ≤ C*majorant R 0 n)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath A.path) x‖ ≤ C*majorant S 0 n :=
  (hb n x).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono R S hR hRS 0 n) hC)

end EulerPacketCylinderField.MatrixCoefficient
end
end EulerChunkUnit

section EulerChunkUnit

/-! Source bounds for the actual pressure metric, linear coefficient and
three quadratic coefficients.  Their common coefficient radius and amplitudes
are independent of the correction order, cutoff and frequency. -/

noncomputable section

namespace EulerPacketCorrectionCoefficients

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerPacketCylinderField
  EulerGevrey
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U)
  (R C0 C1 CI : ℝ) (hR : 0 ≤ R) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hCI : 0 ≤ CI)
  (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : Space → Space →L[ℝ] Space) x‖ ≤ C0*majorant R 0 n)
  (hF1 : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : Space → Space →L[ℝ] Space) x‖ ≤ C1*majorant R 0 n)
  (hFI : ∀ n t x, ‖iteratedFDeriv ℝ n (D.FInv.field t : Space → Space →L[ℝ] Space) x‖ ≤ CI*majorant R 0 n)

include hR hC0 hF in
theorem frameCoefficient_bound (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (frameCoefficient D).path) a‖ ≤ C0*majorant R 0 n :=
  D.F.norm_iteratedFDeriv_translation_le n (C0*majorant R 0 n)
    (mul_nonneg hC0 (majorant_nonneg R hR 0 n)) (hF n) a

include hR hC1 hF1 in
theorem frameTimeCoefficient_bound (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (frameTimeCoefficient D).path) a‖ ≤ C1*majorant R 0 n :=
  D.F₁.norm_iteratedFDeriv_translation_le n (C1*majorant R 0 n)
    (mul_nonneg hC1 (majorant_nonneg R hR 0 n)) (hF1 n) a

include hR hCI hFI in
theorem inverseCoefficient_bound (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (inverseCoefficient D).path) a‖ ≤ CI*majorant R 0 n :=
  D.FInv.norm_iteratedFDeriv_translation_le n (CI*majorant R 0 n)
    (mul_nonneg hCI (majorant_nonneg R hR 0 n)) (hFI n) a

include hR hCI hFI in
theorem metricCoefficient_bound (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (metricCoefficient D).path) a‖ ≤
      (3*CI*CI)*majorant (4*R) 0 n := by
  have hi := inverseCoefficient_bound D R CI hR hCI hFI
  exact MatrixCoefficient.bound_mono_radius (metricCoefficient D) R (4*R) (3*CI*CI)
    hR (by linarith) (by positivity)
    (MatrixCoefficient.comp_bound (inverseCoefficient D) (inverseCoefficient D).adjoint
      R CI CI hR hCI hCI hi ((inverseCoefficient D).adjoint_bound R CI hi)) n a

include hR hC1 hCI hF1 hFI in
theorem linearCoefficient_bound (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (linearCoefficient D).path) a‖ ≤
      (6*CI*C1)*majorant (4*R) 0 n := by
  have hi := inverseCoefficient_bound D R CI hR hCI hFI
  have h1 := frameTimeCoefficient_bound D R C1 hR hC1 hF1
  have hp := MatrixCoefficient.comp_bound (inverseCoefficient D) (frameTimeCoefficient D)
    R CI C1 hR hCI hC1 hi h1
  have hs := MatrixCoefficient.smul_bound ((inverseCoefficient D).comp (frameTimeCoefficient D))
    2 R (3*CI*C1) hp
  apply MatrixCoefficient.bound_mono_radius (linearCoefficient D) R (4*R) (6*CI*C1)
    hR (by linarith) (by positivity) _ n a
  intro k x
  simpa only [linearCoefficient,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
    (hs k x).trans_eq (show (|2| * (3*CI*C1))*majorant R 0 k =
      (6*CI*C1)*majorant R 0 k by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring)

include hR hC0 hCI hF hFI in
theorem quadraticCoefficient_bound (κ : ℝ) (hκ : |κ| ≤ 1) (i : Fin 3) (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (quadraticCoefficient D κ i).path) a‖ ≤
      (3*CI*(C0*R))*majorant (4*R) 0 n := by
  have hi := MatrixCoefficient.bound_mono_radius (inverseCoefficient D) R (4*R) CI
    hR (by linarith) hCI (inverseCoefficient_bound D R CI hR hCI hFI)
  have hunit : ‖(EuclideanSpace.single i 1 : Space)‖ ≤ 1 := by simp
  have hd := MatrixCoefficient.spatialDerivative_bound (frameCoefficient D)
    (EuclideanSpace.single i 1) hunit R C0 hR hC0 (frameCoefficient_bound D R C0 hR hC0 hF)
  have hp := MatrixCoefficient.comp_bound (inverseCoefficient D)
    ((frameCoefficient D).spatialDerivative (EuclideanSpace.single i 1))
    (4*R) CI (C0*R) (by positivity) hCI (by positivity) hi hd
  have hs := MatrixCoefficient.smul_bound
    ((inverseCoefficient D).comp ((frameCoefficient D).spatialDerivative (EuclideanSpace.single i 1)))
    κ (4*R) (3*CI*(C0*R)) hp n a
  exact hs.trans (by
    have hnon : 0 ≤ (3*CI*(C0*R))*majorant (4*R) 0 n :=
      mul_nonneg (by positivity) (majorant_nonneg (4*R) (by positivity) 0 n)
    simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hκ hnon)

end EulerPacketCorrectionCoefficients
end
end EulerChunkUnit


