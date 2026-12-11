-- Prove2me | Definitions.hex_8f.hex_ac.Def_EulerChunk3641_011bz
-- name    : EulerChunk3641_011bz
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:33:43.694857+00:00
-- url     : https://prove2.me/theorems/8fac1d60-b4d9-55ff-a997-4206b8742839
-- title:
--   Euler chunk 011bz
-- statement:
--   Euler chunk 011bz, the next block in the Euler comparator theory: $L^p$-seminorm, multilinear and harmonic constructions with their comparison estimates, following the established staged handoff under handoffs/euler. Formalization note: staged handoff, sandbox lake build OK wall 19.8s (imports narrowed, predecessor only); the chunk imports its declared predecessor Def_EulerChunk3641_011a.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/011bz/chunk_011bz.lean (gate run120).

import Definitions.hex_be.hex_e8.Def_EulerChunk3641_011a
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

section EulerChunkUnit

/-! The literal spatial gradient of an actual scalar cylinder path is an actual vector path. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Finset EulerSmoothLimit
  EulerLiftedGradientSpace EulerCylinderSmoothOrbit EulerLpCylinderTranslation
  EulerCylinderConstantMap EulerCylinderScalarPrimitive EulerCylinderPathProduct
  EulerPacketPointJets EulerPacketProfileRecursion EulerCylinderSobolev
open scoped ContDiff

def gradientComponent (i : Fin 3) : Space →L[ℝ] Space :=
  (toSpanSingleton ℝ (basisVector i)).comp scalarProject

theorem gradientComponent_norm (i : Fin 3) : ‖gradientComponent i‖ ≤ 1 := by
  have h := opNorm_comp_le (toSpanSingleton ℝ (basisVector i)) scalarProject
  simpa only [gradientComponent, norm_toSpanSingleton, scalarProject_norm,
    basisVector, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] using h

theorem gradient_eq_sum (D : LiftTangent →L[ℝ] ℝ) :
    (toDual ℝ Space).symm (D.comp (inl ℝ Space ℝ)) =
      ∑ i : Fin 3, D (standardDirection i.succ) • basisVector i := by
  have hc (i : Fin 3) : component i ((toDual ℝ Space).symm (D.comp (inl ℝ Space ℝ))) =
      D (standardDirection i.succ) := by
    change ((toDual ℝ Space).symm (D.comp (inl ℝ Space ℝ))) i = _
    have h := toDual_symm_apply (𝕜 := ℝ)
      (x := basisVector i) (y := D.comp (inl ℝ Space ℝ))
    simpa only [component, basisVector,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, comp_apply,
      inl_apply, standardDirection_succ] using h
  rw [← sum_components ((toDual ℝ Space).symm (D.comp (inl ℝ Space ℝ)))]
  exact sum_congr rfl (fun i _ => congrArg (fun r : ℝ => r • basisVector i) (hc i))

variable {P T : ℝ} [Fact (0 < P)] (raw : ScalarField)
  (p : C(Icc (0 : ℝ) T,CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (he : ∀ (t : Icc (0 : ℝ) T) x θ,
    raw (t,(x,θ)) = scalarPointField P p hp t (x,(θ : AddCircle P)))

/-- A norm-one scalar embedding retains the actual continuous L² path. -/
def scalarEmbeddingField : Field P T (fun z => scalarEmbed (raw z)) :=
  Field.ofLifted (pathMap P scalarEmbed p) (pathMap_orbit_contDiff P scalarEmbed p hp)
    (fun t x => scalarEmbed (scalarPointField P p hp t x))
    (fun t => scalarEmbed.continuous.comp (scalarPointField_continuous P p hp t))
    (fun t => by
      filter_upwards [map_ae P scalarEmbed (p t),scalarPointField_ae P p hp t] with x hm hs
      exact hm.trans (congrArg scalarEmbed hs))
    (fun t x θ => congrArg scalarEmbed (he t x θ))

include he in
theorem scalarRaw_smooth (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (fun y : LiftTangent => raw (t,y)) := by
  have h : (fun y : LiftTangent => raw (t,y)) =
      fun y : LiftTangent => scalarPointField P p hp t (y.1,(y.2 : AddCircle P)) :=
    funext (fun y => he t y.1 y.2)
  rw [h]
  exact coverField_contDiff P _ (scalarPointField_smooth P p hp t)

/-- This witness is the spatial gradient used by `pressureJet`; it needs no time derivative. -/
def scalarGradientField : Field P T (pressureGradient raw) :=
  (Field.finsetSum (univ : Finset (Fin 3))
    (fun i z => gradientComponent i
      (fderiv ℝ (fun y => scalarEmbed (raw (z.1,y))) z.2 (standardDirection i.succ)))
    (fun i => ((scalarEmbeddingField raw p hp he).derivative i.succ).map (gradientComponent i))).congr
    (fun t x θ => by
      have hd : fderiv ℝ (fun y => scalarEmbed (raw (t,y))) (x,θ) =
          scalarEmbed.comp (fderiv ℝ (fun y => raw (t,y)) (x,θ)) :=
        (scalarEmbed.hasFDerivAt.comp (x,θ)
          (((scalarRaw_smooth raw p hp he t).differentiable (by simp)) (x,θ)).hasFDerivAt).fderiv
      have hpressure : (pressureJet raw (t,(x,θ))).2.comp spatialInjection =
          (fderiv ℝ (fun y => raw (t,y)) (x,θ)).comp (inl ℝ Space ℝ) := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [comp_apply,pressureJet_space,inl_apply]
      change (toDual ℝ Space).symm ((pressureJet raw (t,(x,θ))).2.comp spatialInjection) = _
      rw [hpressure,gradient_eq_sum]
      simp only [Finset.sum_apply,hd,gradientComponent,comp_apply,
        project_embed,toSpanSingleton_apply])

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Spatial support and joint parity of the literal pressure-gradient term. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerPacketPointJets EulerPacketProfileRecursion
open scoped Topology ContDiff

theorem pressureGradient_eq_spatialDual (p : ScalarField) (z : Domain) :
    pressureGradient p z = (toDual ℝ Space).symm
      ((fderiv ℝ (fun y => p (z.1,y)) z.2).comp (inl ℝ Space ℝ)) := by
  have h : (pressureJet p z).2.comp spatialInjection =
      (fderiv ℝ (fun y => p (z.1,y)) z.2).comp (inl ℝ Space ℝ) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [comp_apply,pressureJet_space,inl_apply]
  exact congrArg (toDual ℝ Space).symm h

theorem pressureGradient_zero_outside (p : ScalarField) (t : ℝ)
    (S : Set Space) (hS : IsClosed S)
    (hp : ∀ x, x ∉ S → ∀ θ, p (t,(x,θ)) = 0) (x : Space) (hx : x ∉ S) (θ : ℝ) :
    pressureGradient p (t,(x,θ)) = 0 := by
  have hn : {y : LiftTangent | y.1 ∈ Sᶜ} ∈ 𝓝 (x,θ) :=
    (hS.isOpen_compl.preimage continuous_fst).mem_nhds hx
  have he : (fun y : LiftTangent => p (t,y)) =ᶠ[𝓝 (x,θ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [hn] with y hy
    exact hp y.1 hy y.2
  have hd : fderiv ℝ (fun y : LiftTangent => p (t,y)) (x,θ) = 0 := by
    simpa only [fderiv_const_apply] using he.fderiv_eq (𝕜 := ℝ)
  rw [pressureGradient_eq_spatialDual,hd,zero_comp,map_zero]

theorem pressureGradient_odd (p : ScalarField) (t : ℝ)
    (hp : ContDiff ℝ ∞ (fun y : LiftTangent => p (t,y)))
    (heven : ∀ x θ, p (t,(-x,-θ)) = p (t,(x,θ))) (x : Space) (θ : ℝ) :
    pressureGradient p (t,(-x,-θ)) = -pressureGradient p (t,(x,θ)) := by
  have heq : (fun y : LiftTangent => p (t,-y)) = (fun y : LiftTangent => p (t,y)) :=
    funext (fun y => heven y.1 y.2)
  have hd := ((hp.differentiable (by simp) (-(x,θ))).hasFDerivAt).comp (x,θ)
    ((hasFDerivAt_id (𝕜 := ℝ) (x,θ)).neg)
  have h : fderiv ℝ (fun y : LiftTangent => p (t,y)) (x,θ) =
      -fderiv ℝ (fun y : LiftTangent => p (t,y)) (-(x,θ)) := by
    simpa only [Function.comp_def,heq,comp_neg,comp_id] using hd.fderiv
  have hneg : fderiv ℝ (fun y : LiftTangent => p (t,y)) (-(x,θ)) =
      -fderiv ℝ (fun y : LiftTangent => p (t,y)) (x,θ) := by
    simpa only [neg_neg] using congrArg Neg.neg h.symm
  rw [pressureGradient_eq_spatialDual,pressureGradient_eq_spatialDual]
  change (toDual ℝ Space).symm
    ((fderiv ℝ (fun y : LiftTangent => p (t,y)) (-(x,θ))).comp (inl ℝ Space ℝ)) = _
  rw [hneg,neg_comp,map_neg]

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact coordinate normalization of the actual packet residual.  The
linear, metric, and derivative-free quadratic coefficients are precisely
those constructed in `PacketSourceCorrectionCoefficients`. -/

noncomputable section

namespace EulerPacketCoordinates

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerPacketPointJets EulerPacketProfileRecursion EulerPacketCylinderField
  EulerPacketCorrectionCoefficients EulerTransversePacketProvider
  EulerCylinderPathProduct
open scoped ContDiff

private local instance : NormedAddCommGroup Space := inferInstance
private local instance : NormedSpace ℝ Space := inferInstance

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U)

def transport (κ : ℝ) (Z : VectorField) (z : Domain) : Space :=
  fderiv ℝ (fun y => Z (z.1,y)) z.2 (κ • Z z,⟪D.m₀,Z z⟫_ℝ)

def algebraic (κ : ℝ) (Z : VectorField) (z : Domain) : Space :=
  ∑ i : Fin 3, (Z z) i • rawQuadratic D κ i z (Z z)

def coordinatePressure (k : ℝ) (p : ScalarField) (z : Domain) : Space :=
  k • pressureGradient p z + k^2 • ((pressureJet p z).2 angleDirection • D.m₀)

def liftedPressure (κ : ℝ) (p : ScalarField) (z : Domain) : Space :=
  κ • pressureGradient p z + (pressureJet p z).2 angleDirection • D.m₀

theorem transport_formula (κ : ℝ) (Z : VectorField) (z : Domain) :
    transport D κ Z z =
      κ • fderiv ℝ (fun y => Z (z.1,y)) z.2 (Z z,0) +
      ⟪D.m₀,Z z⟫_ℝ • fderiv ℝ (fun y => Z (z.1,y)) z.2 (0,1) := by
  have he : (κ • Z z,⟪D.m₀,Z z⟫_ℝ) =
      κ • (Z z,(0 : ℝ)) + ⟪D.m₀,Z z⟫_ℝ • ((0 : Space),(1 : ℝ)) := by
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,smul_eq_mul,mul_one,mul_zero,zero_add]
  rw [transport,he,map_add,map_smul,map_smul]

theorem algebraic_formula (κ : ℝ) (Z : VectorField) (z : Domain) :
    algebraic D κ Z z =
      κ • rawInverse D z
        (fderiv ℝ (fun x => rawFrame D (z.1,(x,z.2.2))) z.2.1 (Z z) (Z z)) := by
  let A := fderiv ℝ (fun x => rawFrame D (z.1,(x,z.2.2))) z.2.1
  have hv : (∑ i : Fin 3, (Z z) i • EuclideanSpace.single i 1) = Z z :=
    sum_components (Z z)
  calc
    _ = ∑ i : Fin 3, κ • rawInverse D z (A ((Z z) i • EuclideanSpace.single i 1) (Z z)) := by
      apply Finset.sum_congr rfl
      intro i _
      change (Z z) i • (κ • rawInverse D z (A (EuclideanSpace.single i 1) (Z z))) = _
      simp only [map_smul,smul_apply]
      exact smul_comm _ _ _
    _ = κ • rawInverse D z (A (∑ i : Fin 3, (Z z) i • EuclideanSpace.single i 1) (Z z)) := by
      simp only [map_sum,sum_apply,Finset.smul_sum]
    _ = _ := by rw [hv]

theorem normalized_pressure (k : ℝ) (p : ScalarField) (z : Domain) :
    k • rawInverse D z
      (slowPressure (rawInverse D z) (pressureJet p z) +
        k • fastPressure (D.normalField z) (pressureJet p z)) =
      rawMetric D z (coordinatePressure D k p z) := by
  change k • rawInverse D z
      ((rawInverse D z).adjoint (pressureGradient p z) +
        k • ((pressureJet p z).2 angleDirection • (rawInverse D z).adjoint D.m₀)) =
    rawInverse D z ((rawInverse D z).adjoint
      (k • pressureGradient p z + k^2 • ((pressureJet p z).2 angleDirection • D.m₀)))
  simp only [map_add,map_smul,smul_add,smul_smul,pow_two]
  module

theorem coordinatePressure_eq_lifted (k : ℝ) (hk : k ≠ 0) (p : ScalarField)
    (z : Domain) (hp : DifferentiableAt ℝ (fun y => p (z.1,y)) z.2) :
    coordinatePressure D k p z = liftedPressure D k⁻¹ (k^2 • p) z := by
  have hd : fderiv ℝ (fun y => (k^2 • p) (z.1,y)) z.2 =
      k^2 • fderiv ℝ (fun y => p (z.1,y)) z.2 := by
    convert! (hp.hasFDerivAt.const_smul (k^2)).fderiv using 1
  unfold liftedPressure coordinatePressure
  rw [pressureGradient_eq_spatialDual,pressureGradient_eq_spatialDual,
    pressureJet_angle,pressureJet_angle,hd]
  simp only [smul_comp,map_smul,smul_apply,smul_smul]
  have he : k⁻¹*k^2 = k := by field_simp
  rw [he]
  simp only [smul_eq_mul]

section Fields

variable {P : ℝ} [Fact (0 < P)] {W Wt : VectorField}
  (G : Field P D.T W) (Gt : Field P D.T Wt)

theorem normalized_linear (k : ℝ) (hW : TimeDerivative D.T_pos.le G Gt)
    (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    k • rawInverse D (t,(x,θ))
      (linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) D.T) W (t,(x,θ)))) =
      coordinateTime D k W Wt (t,(x,θ)) +
        rawLinear D (t,(x,θ)) (coordinate D k W (t,(x,θ))) := by
  have hf : D.F₁.field t x (D.FInv.field t x (W (t,(x,θ)))) =
      D.M.field t x (W (t,(x,θ))) := by
    rw [D.strain_equation,D.inverse_right]
  change k • rawInverse D (t,(x,θ))
      ((slicedJet (Icc (0 : ℝ) D.T) W (t,(x,θ))).2 timeDirection +
        D.strain (t,(x,θ)) (W (t,(x,θ)))) = _
  rw [G.slicedJet_temporal D.T_pos Gt hW,coordinateTime_formula]
  simp only [rawInverse,rawLinear,rawFrameTime,coordinate,Data.strain,Data.clamp_coe,
    smul_apply,comp_apply,map_smul,hf,map_add,smul_add,smul_smul,smul_sub]
  module

include G in
theorem normalized_nonlinear (k : ℝ) (hk : k ≠ 0)
    (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    k • rawInverse D (t,(x,θ))
      (slowAdvection (rawInverse D (t,(x,θ)))
          (slicedJet (Icc (0 : ℝ) D.T) W (t,(x,θ)))
          (slicedJet (Icc (0 : ℝ) D.T) W (t,(x,θ))) +
        k • fastAdvection (D.normalField (t,(x,θ)))
          (slicedJet (Icc (0 : ℝ) D.T) W (t,(x,θ)))
          (slicedJet (Icc (0 : ℝ) D.T) W (t,(x,θ)))) =
      transport D k⁻¹ (coordinate D k W) (t,(x,θ)) +
        algebraic D k⁻¹ (coordinate D k W) (t,(x,θ)) := by
  let z : Domain := (t,(x,θ))
  let Z := coordinate D k W
  have hi : rawInverse D z (W z) = k⁻¹ • Z z := by
    dsimp [Z,coordinate]
    rw [smul_smul,inv_mul_cancel₀ hk,one_smul]
  have hs := normalized_spatial_derivative D G k hk t x θ (rawInverse D z (W z),0)
  have ha := normalized_spatial_derivative D G k hk t x θ (0,1)
  change k • rawInverse D z (fderiv ℝ (fun y => W (t,y)) (x,θ)
      (rawInverse D z (W z),0)) =
    rawInverse D z (fderiv ℝ (D.F.field t : Space → Space →L[ℝ] Space) x
      (rawInverse D z (W z)) (Z z)) + fderiv ℝ (fun y => Z (t,y)) (x,θ)
      (rawInverse D z (W z),0) at hs
  have he : (k⁻¹ • Z z,(0 : ℝ)) = k⁻¹ • (Z z,(0 : ℝ)) := by simp
  have hslow : k • rawInverse D z (fderiv ℝ (fun y => W (t,y)) (x,θ)
      (rawInverse D z (W z),0)) =
      k⁻¹ • rawInverse D z (fderiv ℝ (D.F.field t : Space → Space →L[ℝ] Space) x
        (Z z) (Z z)) + k⁻¹ • fderiv ℝ (fun y => Z (t,y)) (x,θ) (Z z,0) :=
    hs.trans (by simp only [hi,he,map_smul,smul_apply])
  simp only [map_zero,zero_apply,map_zero,zero_add] at ha
  have hfast : k • rawInverse D z
      (k • (⟪D.normalField z,W z⟫_ℝ • fderiv ℝ (fun y => W (t,y)) (x,θ) (0,1))) =
      ⟪D.m₀,Z z⟫_ℝ • fderiv ℝ (fun y => Z (t,y)) (x,θ) (0,1) := by
    calc
      _ = (k*⟪D.normalField z,W z⟫_ℝ) •
          (k • rawInverse D z (fderiv ℝ (fun y => W (t,y)) (x,θ) (0,1))) := by
        simp only [map_smul,smul_smul]
        congr 1
        ring
      _ = _ := by rw [← normal_coordinate D k W z,ha]
  change k • rawInverse D z
      ((slicedJet (Icc (0 : ℝ) D.T) W z).2 (spatialInjection (rawInverse D z (W z))) +
        k • (⟪D.normalField z,W z⟫_ℝ •
          (slicedJet (Icc (0 : ℝ) D.T) W z).2 angleDirection)) = _
  rw [slicedJet_space,slicedJet_angle,map_add,smul_add,hslow,hfast,
    transport_formula,algebraic_formula]
  simp only [rawFrame,Data.clamp_coe]
  abel

theorem normalized_residual (k : ℝ) (hk : k ≠ 0) (hW : TimeDerivative D.T_pos.le G Gt)
    (p : ScalarField) (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    k • rawInverse D (t,(x,θ))
      (slicedMomentumResidual (Icc (0 : ℝ) D.T) k⁻¹
        (rawInverse D (t,(x,θ))) (D.strain (t,(x,θ))) (D.normalField (t,(x,θ)))
        W p (t,(x,θ))) =
      coordinateTime D k W Wt (t,(x,θ)) +
        rawLinear D (t,(x,θ)) (coordinate D k W (t,(x,θ))) +
        transport D k⁻¹ (coordinate D k W) (t,(x,θ)) +
        algebraic D k⁻¹ (coordinate D k W) (t,(x,θ)) +
        rawMetric D (t,(x,θ)) (coordinatePressure D k p (t,(x,θ))) := by
  have hl := normalized_linear D G Gt k hW t x θ
  have hn := normalized_nonlinear D G k hk t x θ
  have hp := normalized_pressure D k p (t,(x,θ))
  simp only [map_add,smul_add] at hl hn hp
  simp only [slicedMomentumResidual,inv_inv,map_add,smul_add]
  rw [hl]
  linear_combination (norm := module) hn + hp

end Fields
end EulerPacketCoordinates
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine constant-angle embedding of ordinary spatial L² into cylinder L². -/

noncomputable section

namespace EulerCylinderSpatialEmbedding

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpBochnerRealization

variable (P : ℝ) [Fact (0 < P)]

abbrev SpatialL2 (V : Type*) [NormedAddCommGroup V] := Lp V 2 (volume : Measure Space)

section Embedding

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem lifted_memLp (u : SpatialL2 V) :
    MemLp (fun z : LiftDomain P => u z.1) 2 (liftMeasure P) :=
  (Lp.memLp u).comp_fst (volume : Measure (AddCircle P))

def lift (u : SpatialL2 V) : CylinderL2 P V :=
  (lifted_memLp P u).toLp (fun z : LiftDomain P => u z.1)

omit [NormedSpace ℝ V] in
theorem lift_ae (u : SpatialL2 V) :
    (lift P u : LiftDomain P → V) =ᵐ[liftMeasure P] (fun z => u z.1) :=
  (lifted_memLp P u).coeFn_toLp

omit [NormedSpace ℝ V] in
theorem lift_add (u v : SpatialL2 V) : lift P (u+v) = lift P u+lift P v := by
  apply Lp.ext
  filter_upwards [lift_ae P (u+v), lift_ae P u, lift_ae P v,
    Lp.coeFn_add (lift P u) (lift P v),
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
      (ν := (volume : Measure (AddCircle P)))).ae (Lp.coeFn_add u v)] with z huv hu hv ha hs
  change (lift P (u+v)) z = (lift P u+lift P v) z
  rw [huv, ha]
  change (u+v) z.1 = (lift P u) z+(lift P v) z
  rw [hu,hv]
  exact hs

theorem lift_smul (r : ℝ) (u : SpatialL2 V) : lift P (r • u) = r • lift P u := by
  apply Lp.ext
  filter_upwards [lift_ae P (r • u), lift_ae P u, Lp.coeFn_smul r (lift P u),
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
      (ν := (volume : Measure (AddCircle P)))).ae (Lp.coeFn_smul r u)] with z hru hu ha hs
  change (lift P (r • u)) z = (r • lift P u) z
  rw [hru,ha]
  change (r • u) z.1 = r • (lift P u) z
  rw [hu]
  exact hs

omit [NormedSpace ℝ V] in
/-- The angle factor in the true product-space L² norm is exactly the period. -/
theorem lift_norm_sq (u : SpatialL2 V) : ‖lift P u‖^2 = P*‖u‖^2 := by
  have hP : 0 ≤ P := le_of_lt (Fact.out : 0 < P)
  calc
    _ = ∫ z, ‖(lift P u) z‖^2 ∂liftMeasure P := norm_sq_eq_integral (lift P u)
    _ = ∫ z : LiftDomain P, ‖u z.1‖^2 ∂liftMeasure P := by
      apply integral_congr_ae
      filter_upwards [lift_ae P u] with z hz
      rw [hz]
    _ = ∫ x : Space, ∫ θ : AddCircle P, ‖u x‖^2 := by
      exact integral_prod _ ((memLp_two_iff_integrable_sq_norm
        (lifted_memLp P u).aestronglyMeasurable).mp (lifted_memLp P u))
    _ = P*(∫ x : Space, ‖u x‖^2) := by
      simp only [integral_const, measureReal_def, AddCircle.measure_univ,
        ENNReal.toReal_ofReal hP, smul_eq_mul]
      exact integral_const_mul P (fun x : Space => ‖u x‖^2)
    _ = _ := congrArg (P * ·) (norm_sq_eq_integral u).symm

omit [NormedSpace ℝ V] in
theorem lift_norm_le (u : SpatialL2 V) : ‖lift P u‖ ≤ Real.sqrt P*‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg P) (norm_nonneg u))).mp
  rw [mul_pow, Real.sq_sqrt (le_of_lt (Fact.out : 0 < P))]
  exact le_of_eq (lift_norm_sq P u)

def embeddingLinear : SpatialL2 V →ₗ[ℝ] CylinderL2 P V where
  toFun := lift P
  map_add' := lift_add P
  map_smul' := lift_smul P

def embedding : SpatialL2 V →L[ℝ] CylinderL2 P V :=
  (embeddingLinear P).mkContinuous (Real.sqrt P) (lift_norm_le P)

@[simp] theorem embedding_apply (u : SpatialL2 V) : embedding P u = lift P u := rfl

theorem embedding_norm : ‖embedding (V := V) P‖ ≤ Real.sqrt P :=
  opNorm_le_bound _ (Real.sqrt_nonneg P) (lift_norm_le P)

end Embedding

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem embedding_inner (u v : SpatialL2 V) :
    inner ℝ (embedding P u) (embedding P v) = P*inner ℝ u v := by
  have h := lift_norm_sq P (u+v)
  rw [lift_add, norm_add_sq_real, norm_add_sq_real, lift_norm_sq, lift_norm_sq] at h
  change inner ℝ (lift P u) (lift P v) = _
  nlinarith

end Inner
end EulerCylinderSpatialEmbedding
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual constant-angle embedding preserves the closed gradient
spaces.  Compact ordinary scalar tests give compact cylinder scalar tests,
and the bounded embedding carries their closures into one another. -/

noncomputable section

namespace EulerCylinderSpatialEmbedding

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

def scalarLift (φ : Space → ℝ) : LiftDomain P → ℝ := fun z => φ z.1

theorem scalarLift_compact (φ : Space → ℝ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (scalarLift P φ) := by
  apply HasCompactSupport.intro (hφ.prod (isCompact_univ : IsCompact (univ : Set (AddCircle P))))
  intro z hz
  change φ z.1 = 0
  exact image_eq_zero_of_notMem_tsupport (by simpa only [mem_prod,mem_univ,and_true] using hz)

omit [Fact (0 < P)] in
theorem scalarLift_smooth (φ : Space → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : LiftDomain P) :
    ContDiff ℝ ∞ (localLift P (scalarLift P φ) z) :=
  hφ.comp (contDiff_const.add contDiff_fst)

theorem gradient_component (φ : Space → ℝ) (x : Space) (i : Fin 3) :
    gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have h := toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i 1) (y := fderiv ℝ φ x)
  simpa only [gradient,EuclideanSpace.inner_single_right,conj_trivial,one_mul] using h

omit [Fact (0 < P)] in
theorem scalarLift_gradient (κ : ℝ) (m : Space) (φ : Space → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (z : LiftDomain P) :
    liftedGradient P κ m (scalarLift P φ) z = κ • gradient φ z.1 := by
  have hh : HasFDerivAt (fun y : LiftTangent => z.1+y.1) (fst ℝ Space ℝ) 0 :=
    hasFDerivAt_fst.const_add z.1
  have hf : HasFDerivAt φ (fderiv ℝ φ z.1) (z.1+(0 : LiftTangent).1) := by
    simpa only [Prod.fst_zero,add_zero] using ((hφ.differentiable (by simp)) z.1).hasFDerivAt
  have h := hf.comp (0 : LiftTangent) hh
  have hd : fderiv ℝ (localLift P (scalarLift P φ) z) 0 =
      (fderiv ℝ φ z.1).comp (fst ℝ Space ℝ) := by
    convert! h.fderiv using 1
  ext i
  change κ * (fderiv ℝ (localLift P (scalarLift P φ) z) 0) (EuclideanSpace.single i 1,0) +
    m i * (fderiv ℝ (localLift P (scalarLift P φ) z) 0) (0,1) = κ * gradient φ z.1 i
  rw [hd,gradient_component]
  change κ * fderiv ℝ φ z.1 (EuclideanSpace.single i 1) + m i * fderiv ℝ φ z.1 0 = _
  rw [map_zero,mul_zero,add_zero]

theorem smul_embedding_gradient_mem (κ : ℝ) (m : Space)
    (g : EulerMeanSolenoidal.L2) (hg : g ∈ EulerMeanSolenoidal.gradientSpace) :
    κ • embedding P g ∈ gradientSpace P κ m := by
  let L : EulerMeanSolenoidal.L2 →L[ℝ] LiftL2 P := κ • embedding P
  let K := (gradientSpace P κ m).comap L.toLinearMap
  have hgen : Submodule.span ℝ EulerMeanSolenoidal.gradientGenerators ≤ K := by
    apply Submodule.span_le.mpr
    rintro u ⟨φ,hφc,hφs,hu⟩
    change κ • embedding P u ∈ gradientSpace P κ m
    apply testGradient_mem P κ m
    refine ⟨scalarLift P φ,⟨scalarLift_compact P φ hφc,scalarLift_smooth P φ hφs⟩,?_⟩
    filter_upwards [Lp.coeFn_smul κ (embedding P u),lift_ae P u,
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
        (ν := (volume : Measure (AddCircle P)))).ae hu] with z hs hl hz
    change (κ • embedding P u) z = _
    rw [hs]
    change κ • embedding P u z = _
    rw [show embedding P u z = u z.1 from hl,hz,scalarLift_gradient P κ m φ hφs]
  have hclosed : IsClosed (K : Set EulerMeanSolenoidal.L2) :=
    (gradientSpace_closed P κ m).preimage L.continuous
  exact ((Submodule.span ℝ EulerMeanSolenoidal.gradientGenerators).topologicalClosure_minimal
    hgen hclosed) hg

theorem embedding_gradient_mem (κ : ℝ) (hκ : κ ≠ 0) (m : Space)
    (g : EulerMeanSolenoidal.L2) (hg : g ∈ EulerMeanSolenoidal.gradientSpace) :
    embedding P g ∈ gradientSpace P κ m := by
  have h := (gradientSpace P κ m).smul_mem κ⁻¹ (smul_embedding_gradient_mem P κ m g hg)
  simpa only [smul_smul,inv_mul_cancel₀ hκ,one_smul] using h

end EulerCylinderSpatialEmbedding
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine compact scalar cylinder path supplies the actual lifted
pressure-gradient Field and belongs to the closed lifted gradient space. -/

noncomputable section

namespace EulerPacketPressure

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerPacketPointJets EulerPacketProfileRecursion EulerPacketCylinderField
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerCylinderScalarPrimitive
  EulerCylinderSmoothOrbit EulerCylinderConstantMap EulerCylinderSobolev
  EulerLiftedWeakDerivative EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ}

def rawGradient (κ : ℝ) (m : Space) (p : ScalarField) (z : Domain) : Space :=
  κ • pressureGradient p z + (pressureJet p z).2 angleDirection • m

omit [Fact (0 < P)] in
theorem rawGradient_cover (κ : ℝ) (m : Space) (p : ScalarField)
    (φ : LiftDomain P → ℝ) (t : ℝ)
    (he : ∀ x θ, p (t,(x,θ)) = φ (x,(θ : AddCircle P))) (x : Space) (θ : ℝ) :
    rawGradient κ m p (t,(x,θ)) = liftedGradient P κ m φ (x,(θ : AddCircle P)) := by
  have hd : fderiv ℝ (fun y : LiftTangent => p (t,y)) (x,θ) =
      fieldFDeriv P φ (x,(θ : AddCircle P)) := by
    have hh : (fun y : LiftTangent => p (t,y)) =
        fun y => φ (y.1,(y.2 : AddCircle P)) := funext (fun y => he y.1 y.2)
    rw [hh,coverField_fderiv]
  let A := fieldFDeriv P φ (x,(θ : AddCircle P))
  have hi (i : Fin 3) : ((toDual ℝ Space).symm (A.comp (inl ℝ Space ℝ))) i =
      A (EuclideanSpace.single i 1,0) := by
    have h := toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i 1)
      (y := A.comp (inl ℝ Space ℝ))
    simpa only [EuclideanSpace.inner_single_right,conj_trivial,one_mul,comp_apply,inl_apply] using h
  rw [rawGradient,pressureGradient_eq_spatialDual,pressureJet_angle,hd]
  ext i
  change κ*((toDual ℝ Space).symm (A.comp (inl ℝ Space ℝ))) i + A (0,1)*m i =
    κ*A (EuclideanSpace.single i 1,0)+m i*A (0,1)
  rw [hi]
  ring

variable (p : ScalarField) (q : C(Icc (0 : ℝ) T,CylinderL2 P ℝ))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a q))
  (he : ∀ (t : Icc (0 : ℝ) T) x θ, p (t,(x,θ)) = scalarPointField P q hq t (x,(θ : AddCircle P)))

def angularGradientField (m : Space) :
    Field P T (fun z => (pressureJet p z).2 angleDirection • m) :=
  (((scalarEmbeddingField p q hq he).derivative 0).map
    ((toSpanSingleton ℝ m).comp scalarProject)).congr (fun t x θ => by
      have hd : fderiv ℝ (fun y => scalarEmbed (p (t,y))) (x,θ) =
          scalarEmbed.comp (fderiv ℝ (fun y => p (t,y)) (x,θ)) :=
        (scalarEmbed.hasFDerivAt.comp (x,θ)
          (((scalarRaw_smooth p q hq he t).differentiable (by simp)) (x,θ)).hasFDerivAt).fderiv
      simp only [pressureJet_angle,hd,comp_apply,project_embed,toSpanSingleton_apply,
        standardDirection_zero])

def liftedGradientField (κ : ℝ) (m : Space) : Field P T (rawGradient κ m p) :=
  ((scalarGradientField p q hq he).smul κ).add (angularGradientField P p q hq he m)

include he in
theorem scalarPointField_compact (S : Set Space) (hS : IsCompact S)
    (hz : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ, p (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) : HasCompactSupport (scalarPointField P q hq t) := by
  apply HasCompactSupport.intro (hS.prod (isCompact_univ : IsCompact (univ : Set (AddCircle P))))
  intro z hzs
  have hzS : z.1 ∉ S := by simpa only [mem_prod,mem_univ,and_true] using hzs
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have hh := he t z.1 θ
  rw [hθ] at hh
  exact hh.symm.trans (hz t z.1 hzS θ)

theorem liftedGradientField_mem (κ : ℝ) (m : Space) (S : Set Space) (hS : IsCompact S)
    (hz : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ, p (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) :
    (liftedGradientField P p q hq he κ m).path t ∈ gradientSpace P κ m := by
  apply testGradient_mem P κ m
  refine ⟨scalarPointField P q hq t,⟨scalarPointField_compact P p q hq he S hS hz t,
    scalarPointField_smooth P q hq t⟩,?_⟩
  let G := liftedGradientField P p q hq he κ m
  filter_upwards [pointField_ae P G.path G.orbit t] with z hG
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have hraw := G.raw_eq t z.1 θ
  have hgrad := rawGradient_cover P κ m p (scalarPointField P q hq t) t (he t) z.1 θ
  rw [hθ] at hraw hgrad
  exact hG.trans (hraw.symm.trans hgrad)

end EulerPacketPressure

namespace EulerPacketCoordinates

open Set EulerSmoothLimit EulerTransversePacketProvider EulerPacketPressure
  EulerPacketCylinderField EulerPacketProfileRecursion EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderScalarPrimitive EulerPacketPointJets
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)
  (k : ℝ) (hk : k ≠ 0) (p : ScalarField)
  (q : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a q))
  (he : ∀ (t : Icc (0 : ℝ) D.T) x θ, p (t,(x,θ)) = scalarPointField P q hq t (x,(θ : AddCircle P)))

def compactPressureField : Field P D.T (coordinatePressure D k p) :=
  ((liftedGradientField P p q hq he k⁻¹ D.m₀).smul (k^2)).congr (fun t x θ => by
    change k • pressureGradient p (t,(x,θ)) +
      k^2 • ((pressureJet p (t,(x,θ))).2 angleDirection • D.m₀) =
      k^2 • (k⁻¹ • pressureGradient p (t,(x,θ)) +
        (pressureJet p (t,(x,θ))).2 angleDirection • D.m₀)
    simp only [smul_add,smul_smul]
    rw [show k^2*k⁻¹ = k by field_simp [hk]])

theorem compactPressureField_mem (S : Set Space) (hS : IsCompact S)
    (hz : ∀ (t : Icc (0 : ℝ) D.T) x, x ∉ S → ∀ θ, p (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) D.T) :
    (compactPressureField D k hk p q hq he).path t ∈ gradientSpace P k⁻¹ D.m₀ :=
  (gradientSpace P k⁻¹ D.m₀).smul_mem (k^2)
    (liftedGradientField_mem P p q hq he k⁻¹ D.m₀ S hS hz t)

end EulerPacketCoordinates
end
end EulerChunkUnit


