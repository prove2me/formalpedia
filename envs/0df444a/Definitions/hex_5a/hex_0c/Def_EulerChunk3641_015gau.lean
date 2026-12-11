-- Prove2me | Definitions.hex_5a.hex_0c.Def_EulerChunk3641_015gau
-- name    : EulerChunk3641_015gau
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:20:45.799495+00:00
-- url     : https://prove2.me/theorems/5a0c66b8-6262-589e-844a-2cda2d4079fe
-- title:
--   EulerChunk3641_015gau
-- statement:
--   EulerChunk3641_015gau is a chunk in the Euler development, the 015ga successor importing only the published Def_EulerChunk3641_015fbu module. It develops the source bounds for the actual transverse history and its terminal trace, gathering the quantitative orbit bounds needed for the cylinder field argument.

import Definitions.hex_36.hex_9d.Def_EulerChunk3641_015fbu
section EulerChunkUnit

/-!
# Source bounds for the actual transverse history and its terminal trace

The only quantitative inputs are the literal source coefficient jets and
the forcing's fixed-Sobolev mixed-word bounds. The output is the constructed
history path and its actual terminal coordinate, at the identical radius.
-/

noncomputable section

namespace EulerTransversePacketProvider.Data

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerTransverseBoundedFrame EulerGevrey
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

theorem frame_spatial_bound (n : ℕ) (C : ℝ)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (D.F.field t : Space → Space →L[ℝ] Space) x‖ ≤ C)
    (t : Icc (0 : ℝ) D.T) (x : Space) :
    ‖iteratedFDeriv ℝ n (D.frame.field t : Space → U →L[ℝ] Space) x‖ ≤ C :=
  coefficient_derivative_bound D.m₀ D.R D.F n C hb t x

theorem frameDerivative_spatial_bound (n : ℕ) (C : ℝ)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : Space → Space →L[ℝ] Space) x‖ ≤ C)
    (t : Icc (0 : ℝ) D.T) (x : Space) :
    ‖iteratedFDeriv ℝ n (D.frameDerivative.field t : Space → U →L[ℝ] Space) x‖ ≤ C :=
  coefficient_derivative_bound D.m₀ D.R D.F₁ n C hb t x

end EulerTransversePacketProvider.Data

namespace EulerLpCylinderTranslation

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerParameterWordGevrey
open scoped ContDiff

theorem trace_block_le (P : ℝ) [Fact (0 < P)]
    {K V ι : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (directions : ι → LiftTangent) (q : ℕ) (p : C(K,CylinderL2 P V))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) (t : K) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => translate P b (p t)) n a ≤
      block directions q (fun b => pathTranslate P b p) n a := by
  let L : C(K,CylinderL2 P V) →L[ℝ] CylinderL2 P V := ContinuousMap.evalCLM ℝ t
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro f
    change ‖f t‖ ≤ 1*‖f‖
    simpa only [one_mul] using f.norm_coe_le_norm t
  exact (block_comp_clm_le directions q L _ hp n a).trans
    ((mul_le_mul_of_nonneg_right hL (block_nonneg directions q _ n a)).trans_eq (one_mul _))

end EulerLpCylinderTranslation

namespace EulerTransversePacketProvider.HistoryData

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerPacketProfileRecursion EulerGevrey EulerParameterWordGevrey
  EulerTransverseFixedSobolev EulerFixedEvolutionSobolev
  EulerTimeLpGramSobolev EulerTimeLpAccelerationSobolev
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) {raw : VectorField} (G : Forcing P D raw)
  {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (Rc C₀ C₁ CH Cf R : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀)
  (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf)
  (hbF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : Space → Space →L[ℝ] Space) x‖ ≤ C₀*majorant Rc 0 n)
  (hbF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : Space → Space →L[ℝ] Space) x‖ ≤ C₁*majorant Rc 0 n)
  (hbH : ∀ n t x, ‖iteratedFDeriv ℝ n (B.H.field t : Space → Space →L[ℝ] Space) x‖ ≤ CH*majorant Rc 0 n)
  (hRweak : 2*blockCost ι q D.T Rc C₀ C₁ CH D.frameLower Cf*(sobolevCoefficientRadius ι Rc+1) ≤ R)
  (hRstrong : 2*gramBlockCost ι q D.frameLower Rc C₀
    (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf 1)*(sobolevCoefficientRadius ι Rc+1) ≤ R)
  (hT1 : D.T ≤ 1) (d : ℕ)
  (hforce : ∀ n, block directions q (fun a => pathTranslate P a (forcingPath G)) n 0 ≤ Cf*majorant R d n)

include hdir hRc hC₀ hC₁ hCH hCf hbF hbF₁ hbH hRweak hRstrong hT1 hforce

/-- True continuous coordinate velocity of the actual zero-endpoint solve. -/
theorem source_coordinate_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a (B.coordinatePath G)) n 0 ≤
      traceCost D.T*majorant R (d+2) n := by
  exact B.coefficients.continuousVelocity_block_bound P directions hdir q
    D.frame.translation_contDiff D.frameDerivative.translation_contDiff B.H.translation_contDiff
    Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
    (fun j a => D.frame.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (D.frame_spatial_bound j _ (hbF j)) a)
    (fun j a => D.frameDerivative.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₁ (majorant_nonneg Rc hRc 0 j)) (D.frameDerivative_spatial_bound j _ (hbF₁ j)) a)
    (fun j a => B.H.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hCH (majorant_nonneg Rc hRc 0 j)) (hbH j) a)
    hRweak hRstrong hT1 (forcingPath G) G.path_orbit d hforce n 0

/-- The actual terminal trace used by the forward solve has the same bound. -/
theorem source_terminal_bound (n : ℕ) :
    block directions q (fun a => translate P a ((B.terminalInitial G).value : CylinderL2 P U)) n 0 ≤
      traceCost D.T*majorant R (d+2) n :=
  (trace_block_le P directions q (B.coordinatePath G) (B.coordinatePath_orbit G)
    ⟨D.T,D.T_pos.le,le_rfl⟩ n 0).trans
      (B.source_coordinate_bound G directions hdir q Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
        hbF hbF₁ hbH hRweak hRstrong hT1 d hforce n)

/-- Literal history velocity, with the fixed reference-plane contraction already discharged. -/
theorem source_velocity_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a (B.velocityPath G)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C₀*traceCost D.T)*majorant R (d+2) n := by
  exact B.coefficients.physicalVelocity_block_bound P directions hdir q
    D.frame.translation_contDiff D.frameDerivative.translation_contDiff B.H.translation_contDiff
    Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
    (fun j a => D.frame.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (D.frame_spatial_bound j _ (hbF j)) a)
    (fun j a => D.frameDerivative.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₁ (majorant_nonneg Rc hRc 0 j)) (D.frameDerivative_spatial_bound j _ (hbF₁ j)) a)
    (fun j a => B.H.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hCH (majorant_nonneg Rc hRc 0 j)) (hbH j) a)
    hRweak hRstrong hT1 (forcingPath G) G.path_orbit d hforce n

/-- The genuine history time derivative, at the identical spatial radius. -/
theorem source_derivative_bound
    (hRuniform : 2*gramBlockCost ι q D.frameLower Rc C₀
      (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf (traceCost D.T))*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (n : ℕ) :
    block directions q (fun a => pathTranslate P a (B.derivativePath G)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C₁*traceCost D.T+
        3*sobolevCoefficientAmplitude ι q Rc C₀)*majorant R (d+3) n := by
  exact B.coefficients.physicalDerivative_block_bound P directions hdir q
    D.frame.translation_contDiff D.frameDerivative.translation_contDiff B.H.translation_contDiff
    Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
    (fun j a => D.frame.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (D.frame_spatial_bound j _ (hbF j)) a)
    (fun j a => D.frameDerivative.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC₁ (majorant_nonneg Rc hRc 0 j)) (D.frameDerivative_spatial_bound j _ (hbF₁ j)) a)
    (fun j a => B.H.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hCH (majorant_nonneg Rc hRc 0 j)) (hbH j) a)
    hRweak hRstrong hT1 hRuniform (forcingPath G) G.path_orbit d hforce n

end EulerTransversePacketProvider.HistoryData
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Same-radius bounds for the actual forward time right side

The coordinate and physical right sides are the literal bounded coefficient
expressions in (12) and its physical reconstruction. They preserve the input
external radius and shift. Scalar time weights commute with these expressions;
in particular no derivative of the positive profile is used.
-/

noncomputable section

namespace EulerSourceCylinderTimeBounds

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerSourceCylinderForcing EulerSourceForwardCoefficient EulerTransverseForwardCoefficientGevrey
  EulerOperatorGevreyCalculus EulerGevrey EulerParameterWordGevrey EulerTimeLpGramGevrey
  EulerContinuousTimeWeight
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K U E ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (S : Set Space) (hS : MeasurableSet S)
  (Q Q₁ : SmoothCoefficientPath K (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(K,Supported P E S hS)) (a : C(K,Supported P U S hS))

def coordinateRhs : C(K,Supported P U S hS) :=
  supportedMultiplierMap P S hS (sourceGenerator Q Q₁ c hc hQ) a+
    projectedForcing P S hS Q c hc hQ f

def physicalRhs : C(K,Supported P E S hS) :=
  supportedMultiplierMap P S hS Q₁.field a+
    supportedMultiplierMap P S hS Q.field (coordinateRhs P S hS Q Q₁ c hc hQ f a)

theorem coordinateRhs_contDiff
    (hf : ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b (includePath P S hS f)))
    (ha : ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b (includePath P S hS a))) :
    ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b
      (includePath P S hS (coordinateRhs P S hS Q Q₁ c hc hQ f a))) := by
  have h₁ := supported_product_orbit_contDiff P (sourceGenerator Q Q₁ c hc hQ)
    (sourceGenerator_translation_contDiff Q Q₁ c hc hQ) S hS a ha
  have h₂ := projectedForcing_contDiff P S hS Q c hc hQ f hf
  simpa only [coordinateRhs,map_add] using h₁.add h₂

theorem physicalRhs_contDiff
    (hf : ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b (includePath P S hS f)))
    (ha : ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b (includePath P S hS a))) :
    ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b
      (includePath P S hS (physicalRhs P S hS Q Q₁ c hc hQ f a))) := by
  have h₁ := supported_product_orbit_contDiff P Q₁.field Q₁.translation_contDiff S hS a ha
  have h₂ := supported_product_orbit_contDiff P Q.field Q.translation_contDiff S hS
    (coordinateRhs P S hS Q Q₁ c hc hQ f a) (coordinateRhs_contDiff P S hS Q Q₁ c hc hQ f a hf ha)
  simpa only [physicalRhs,map_add] using h₁.add h₂

def coordinateCost (ι : Type*) [Fintype ι] (q : ℕ) (Ri C₀ C₁ Df Da : ℝ) : ℝ :=
  3*sobolevCoefficientAmplitude ι q (4*Ri) (18*Ri*C₀*C₁)*Da+
    3*sobolevCoefficientAmplitude ι q (4*Ri) (3*Ri*C₀)*Df

def physicalCost (ι : Type*) [Fintype ι] (q : ℕ) (Ri C₀ C₁ Df Da : ℝ) : ℝ :=
  3*sobolevCoefficientAmplitude ι q (4*Ri) C₁*Da+
    3*sobolevCoefficientAmplitude ι q (4*Ri) C₀*coordinateCost ι q Ri C₀ C₁ Df Da

theorem coordinateRhs_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hf : ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b (includePath P S hS f)))
    (ha : ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b (includePath P S hS a)))
    (Rc C₀ C₁ Ri R Df Da : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hDf : 0 ≤ Df) (hDa : 0 ≤ Da) (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
    (hR : sobolevCoefficientRadius ι (4*Ri) ≤ R)
    (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : Space → U →L[ℝ] E) x‖ ≤ C₀*majorant Rc 0 n)
    (hbQ₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q₁.field t : Space → U →L[ℝ] E) x‖ ≤ C₁*majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n, block directions q (fun b : LiftTangent => pathTranslate P b (includePath P S hS f)) n 0 ≤ Df*majorant R d n)
    (hba : ∀ n, block directions q (fun b : LiftTangent => pathTranslate P b (includePath P S hS a)) n 0 ≤ Da*majorant R d n)
    (n : ℕ) :
    block directions q (fun b : LiftTangent => pathTranslate P b
      (includePath P S hS (coordinateRhs P S hS Q Q₁ c hc hQ f a))) n 0 ≤
      coordinateCost ι q Ri C₀ C₁ Df Da*majorant R d n := by
  obtain ⟨hi,-⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  let B := sourceGenerator Q Q₁ c hc hQ
  have hB := sourceGenerator_translation_contDiff Q Q₁ c hc hQ
  have hbB := sourceGenerator_translation_bound Q Q₁ c hc hQ Rc C₀ C₁ Ri hRc hC₀ hC₁ hRi hbQ hbQ₁
  have hfirst := product_orbit_block_bound P B hB directions hd q (includePath P S hS a) ha
    (4*Ri) (18*Ri*C₀*C₁) R Da (by positivity) (by positivity) hDa hR hbB d hba n
  have hsecond := projectedForcing_block_bound P S hS Q c hc hQ directions hd q f hf
    Rc C₀ Ri R Df hRc hC₀ hDf hRi hR hbQ d hbf n
  have hsum := block_add_le directions q
    (fun b : LiftTangent => pathTranslate P b (includePath P S hS
      (supportedMultiplierMap P S hS B a)))
    (fun b : LiftTangent => pathTranslate P b (includePath P S hS
      (projectedForcing P S hS Q c hc hQ f)))
    (supported_product_orbit_contDiff P B hB S hS a ha)
    (projectedForcing_contDiff P S hS Q c hc hQ f hf) n 0
  have hbound := hsum.trans (add_le_add hfirst hsecond)
  simpa only [coordinateRhs,coordinateCost,B,map_add,Pi.add_def,add_mul] using hbound

theorem physicalRhs_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hf : ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b (includePath P S hS f)))
    (ha : ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b (includePath P S hS a)))
    (Rc C₀ C₁ Ri R Df Da : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hDf : 0 ≤ Df) (hDa : 0 ≤ Da) (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
    (hR : sobolevCoefficientRadius ι (4*Ri) ≤ R)
    (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : Space → U →L[ℝ] E) x‖ ≤ C₀*majorant Rc 0 n)
    (hbQ₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q₁.field t : Space → U →L[ℝ] E) x‖ ≤ C₁*majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n, block directions q (fun b : LiftTangent => pathTranslate P b (includePath P S hS f)) n 0 ≤ Df*majorant R d n)
    (hba : ∀ n, block directions q (fun b : LiftTangent => pathTranslate P b (includePath P S hS a)) n 0 ≤ Da*majorant R d n)
    (n : ℕ) :
    block directions q (fun b : LiftTangent => pathTranslate P b
      (includePath P S hS (physicalRhs P S hS Q Q₁ c hc hQ f a))) n 0 ≤
      physicalCost ι q Ri C₀ C₁ Df Da*majorant R d n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hq (j : ℕ) (b : Space) :
      ‖iteratedFDeriv ℝ j (translateCoefficientPath Q.field) b‖ ≤ C₀*majorant (4*Ri) 0 j :=
    (Q.norm_iteratedFDeriv_translation_le j _ (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (hbQ j) b).trans
      (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hC₀)
  have hq₁ (j : ℕ) (b : Space) :
      ‖iteratedFDeriv ℝ j (translateCoefficientPath Q₁.field) b‖ ≤ C₁*majorant (4*Ri) 0 j :=
    (Q₁.norm_iteratedFDeriv_translation_le j _ (mul_nonneg hC₁ (majorant_nonneg Rc hRc 0 j)) (hbQ₁ j) b).trans
      (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hC₁)
  have hcost : 0 ≤ coordinateCost ι q Ri C₀ C₁ Df Da := by
    unfold coordinateCost
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num)
        (sobolevCoefficientAmplitude_nonneg q (4*Ri) (18*Ri*C₀*C₁) (by positivity) (by positivity))) hDa)
      (mul_nonneg (mul_nonneg (by norm_num)
        (sobolevCoefficientAmplitude_nonneg q (4*Ri) (3*Ri*C₀) (by positivity) (by positivity))) hDf)
  have hcoord := coordinateRhs_contDiff P S hS Q Q₁ c hc hQ f a hf ha
  have hbcoord := coordinateRhs_block_bound P S hS Q Q₁ c hc hQ f a directions hd q hf ha
    Rc C₀ C₁ Ri R Df Da hRc hC₀ hC₁ hDf hDa hRi hR hbQ hbQ₁ d hbf hba
  have hfirst := product_orbit_block_bound P Q₁.field Q₁.translation_contDiff directions hd q
    (includePath P S hS a) ha (4*Ri) C₁ R Da (by positivity) hC₁ hDa hR hq₁ d hba n
  have hsecond := product_orbit_block_bound P Q.field Q.translation_contDiff directions hd q
    (includePath P S hS (coordinateRhs P S hS Q Q₁ c hc hQ f a)) hcoord
    (4*Ri) C₀ R (coordinateCost ι q Ri C₀ C₁ Df Da) (by positivity) hC₀ hcost hR hq d hbcoord n
  have hsum := block_add_le directions q
    (fun b : LiftTangent => pathTranslate P b (includePath P S hS (supportedMultiplierMap P S hS Q₁.field a)))
    (fun b : LiftTangent => pathTranslate P b (includePath P S hS
      (supportedMultiplierMap P S hS Q.field (coordinateRhs P S hS Q Q₁ c hc hQ f a))))
    (supported_product_orbit_contDiff P Q₁.field Q₁.translation_contDiff S hS a ha)
    (supported_product_orbit_contDiff P Q.field Q.translation_contDiff S hS _ hcoord) n 0
  have hbound := hsum.trans (add_le_add hfirst hsecond)
  simpa only [physicalRhs,physicalCost,map_add,Pi.add_def,add_mul] using hbound

theorem coordinateRhs_weight (g : C(K,ℝ)) :
    coordinateRhs P S hS Q Q₁ c hc hQ (weight g f) (weight g a) =
      weight g (coordinateRhs P S hS Q Q₁ c hc hQ f a) := by
  simp only [coordinateRhs,projectedForcing,supportedMultiplier_weight,map_add]

theorem physicalRhs_weight (g : C(K,ℝ)) :
    physicalRhs P S hS Q Q₁ c hc hQ (weight g f) (weight g a) =
      weight g (physicalRhs P S hS Q Q₁ c hc hQ f a) := by
  simp only [physicalRhs,coordinateRhs_weight,supportedMultiplier_weight,map_add]

end EulerSourceCylinderTimeBounds
end
end EulerChunkUnit

section EulerChunkUnit

/-! The bounded time-right-side estimate applies to the actual PDE time derivative divided by g. -/

noncomputable section

namespace EulerSourceCylinderEquation

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerSourceCylinderTimeBounds EulerSourceCylinderForwardSobolev EulerContinuousTimeWeight
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported P E S hS)) (a₀ : Supported P U S hS)

theorem velocityDerivative_eq_physicalRhs :
    velocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ =
      physicalRhs P S hS Q Q₁ c hc hQ f (coordinates P S hS T hT Q Q₁ c hc hQ f a₀) := rfl

variable (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)

/-- This is A_t/g, obtained from the actual equation rather than differentiating A/g. -/
def normalizedVelocityDerivative : C(Icc (0 : ℝ) T,Supported P E S hS) :=
  physicalRhs P S hS Q Q₁ c hc hQ f
    (normalizedCoordinates P T hT S hS Q Q₁ c hc hQ g hg f a₀)

theorem velocityDerivative_weight_eq :
    velocityDerivative P S hS T hT Q Q₁ c hc hQ (weight g f) a₀ =
      weight g (normalizedVelocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ g hg) := by
  rw [velocityDerivative_eq_physicalRhs,coordinates_weight_eq]
  exact physicalRhs_weight P S hS Q Q₁ c hc hQ f _ g

theorem normalized_full_velocityDerivative_eq :
    normalize g hg (includePath P S hS
      (velocityDerivative P S hS T hT Q Q₁ c hc hQ (weight g f) a₀)) =
      includePath P S hS (normalizedVelocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ g hg) := by
  rw [velocityDerivative_weight_eq,include_weight,normalize_weight]

end EulerSourceCylinderEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual forward coordinate and time-derivative bounds at one radius

The source propagator bound is used only on the support half-ball. The real
physical time derivative, divided by g, obeys the same fixed-Hq external-word
radius as the forcing and spends just the solve's one shift.
-/

noncomputable section

namespace EulerSourceCylinderForwardSobolev

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerMeanCoefficients
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderCoefficients
  EulerSourceCylinderForward EulerSourceCylinderForcing EulerSourceForwardCoefficient
  EulerSourceCylinderEquation EulerSourceCylinderTimeBounds
  EulerGevrey EulerParameterWordGevrey EulerLinearDuhamel EulerLinearFundamentalExistence
  EulerTimeLpGramGevrey
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U E ι : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (T : ℝ) (hT : 0 ≤ T) (S : Set Space) (hS : MeasurableSet S)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
  (f : C(Icc (0 : ℝ) T,Supported P E S hS)) (a₀ : Supported P U S hS)

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (Space →ᵇ U →L[ℝ] U) := inferInstance

theorem normalizedCoordinates_contDiff (hSc : IsCompact S)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (includePath P S hS f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a (a₀ : CylinderL2 P U))) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (includePath P S hS
      (normalizedCoordinates P T hT S hS Q Q₁ c hc hQ g hg f a₀))) :=
  EulerLpCylinderRegularForward.source_solution_contDiff P T hT univ MeasurableSet.univ
    (sourceGenerator Q Q₁ c hc hQ) (sourceGenerator_translation_contDiff Q Q₁ c hc hQ)
    S hS hSc isOpen_univ (subset_univ _) g hg (projectedForcing P S hS Q c hc hQ f) a₀
    (projectedForcing_contDiff P S hS Q c hc hQ f hf) ha₀

variable (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (Ω : Set Space) (hΩ : MeasurableSet Ω) (hSc : IsCompact S) (hΩo : IsOpen Ω) (hsub : S ⊆ Ω)
  (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1/2 : ℝ))
  (hg₀ : g ⟨0,le_rfl,hT⟩ = 1)
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (includePath P S hS f)))
  (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a (a₀ : CylinderL2 P U)))
  (C A D Rc C₀ C₁ Ri R : ℝ)
  (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
  (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : Space → U →L[ℝ] E) x‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q₁.field t : Space → U →L[ℝ] E) x‖ ≤ C₁*majorant Rc 0 n)
  (hRforcing : sobolevCoefficientRadius ι (4*Ri) ≤ R)
  (hR : 2*forwardSobolevCost ι q T C A (forcingCost ι q Ri C₀*D) (18*Ri*C₀*C₁) (4*Ri)*
    (sobolevCoefficientRadius ι (4*Ri)+1) ≤ R)
  (hH3 : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x : Space, ‖x‖ ≤ (1/2 : ℝ) →
    ‖((fundamentalPath T hT (sourceGenerator Q Q₁ c hc hQ)).forward t x).comp
      ((fundamentalPath T hT (sourceGenerator Q Q₁ c hc hQ)).backward s x)‖ ≤ C*g t/g s)
  (d : ℕ)
  (hforce : ∀ n, block directions q
    (fun a : LiftTangent => pathTranslate P a (includePath P S hS f)) n 0 ≤ D*majorant R d n)
  (hinitial : ∀ n, block directions q
    (fun a : LiftTangent => translate P a (a₀ : CylinderL2 P U)) n 0 ≤ A*majorant R d n)

include hd hΩ hSc hΩo hsub hΩball hg₀ hf ha₀ hC hA hD hRc hC₀ hC₁ hRi hbQ hbQ₁ hRforcing hR hH3 hforce hinitial

theorem coordinate_forward_block_bound (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (includePath P S hS
      (normalizedCoordinates P T hT S hS Q Q₁ c hc hQ g hg f a₀))) n 0 ≤ majorant R (d+1) n := by
  obtain ⟨hi,-⟩ := EulerTransverseForwardCoefficientGevrey.inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hcost : 0 ≤ forcingCost ι q Ri C₀ := mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg q (4*Ri) (3*Ri*C₀) (by positivity) (by positivity))
  exact source_forward_block_bound P directions hd q T hT Q Q₁ c hc hQ Ω S hΩ hS hSc hΩo hsub hΩball
    g hg hg₀ (projectedForcing P S hS Q c hc hQ f) a₀
    (projectedForcing_contDiff P S hS Q c hc hQ f hf) ha₀
    C A (forcingCost ι q Ri C₀*D) Rc C₀ C₁ Ri R hC hA (mul_nonneg hcost hD) hRc hC₀ hC₁ hRi
    hbQ hbQ₁ hR hH3 d
    (projectedForcing_block_bound P S hS Q c hc hQ directions hd q f hf Rc C₀ Ri R D
      hRc hC₀ hD hRi hRforcing hbQ d hforce) hinitial n

/-- The bounded field is the actual time derivative divided by g, by
normalized_full_velocityDerivative_eq. No profile derivative appears. -/
theorem derivative_forward_block_bound (hRone : 1 ≤ R) (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (includePath P S hS
      (normalizedVelocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ g hg))) n 0 ≤
      physicalCost ι q Ri C₀ C₁ D 1*majorant R (d+1) n := by
  have hub := coordinate_forward_block_bound P T hT S hS Q Q₁ c hc hQ g hg f a₀
    directions hd q Ω hΩ hSc hΩo hsub hΩball hg₀ hf ha₀ C A D Rc C₀ C₁ Ri R
    hC hA hD hRc hC₀ hC₁ hRi hbQ hbQ₁ hRforcing hR hH3 d hforce hinitial
  have hforce' (j : ℕ) : block directions q
      (fun a : LiftTangent => pathTranslate P a (includePath P S hS f)) j 0 ≤ D*majorant R (d+1) j :=
    (hforce j).trans (mul_le_mul_of_nonneg_left
      (majorant_mono_shift R hRone d (d+1) j (by omega)) hD)
  exact physicalRhs_block_bound P S hS Q Q₁ c hc hQ f
    (normalizedCoordinates P T hT S hS Q Q₁ c hc hQ g hg f a₀) directions hd q hf
    (normalizedCoordinates_contDiff P T hT S hS Q Q₁ c hc hQ g hg f a₀ hSc hf ha₀)
    Rc C₀ C₁ Ri R D 1 hRc hC₀ hC₁ hD zero_le_one hRi hRforcing hbQ hbQ₁
    (d+1) hforce' (fun j => by simpa only [one_mul] using hub j) n

end EulerSourceCylinderForwardSobolev
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The source forward estimates apply to the actual packet paths

The input bound below is on the literal forcing divided by g. The weighted
Duhamel identities identify the result with the actual unweighted solution,
and with its actual time derivative divided by g. No g derivative or profile
extremum is introduced.
-/

noncomputable section

namespace EulerTransversePacketProvider.Forcing

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerPacketProfileRecursion EulerGevrey EulerParameterWordGevrey EulerContinuousTimeWeight
  EulerSourceCylinderForwardSobolev EulerSourceCylinderEquation EulerSourceCylinderTimeBounds
  EulerSourceCylinderForward EulerSourceForwardCoefficient EulerLinearFundamentalExistence
  EulerTimeLpGramGevrey EulerLinearDuhamel
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (Space →ᵇ U →L[ℝ] U) := inferInstance

variable
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)
  (g : C(Icc (0 : ℝ) D.T,ℝ)) (hg : ∀ t, 0 < g t)
  {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (Ω : Set Space) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω) (hsub : D.support ⊆ Ω)
  (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1/2 : ℝ))
  (hg0 : g ⟨0,le_rfl,D.T_pos.le⟩ = 1)
  (C A Cf Rc C₀ C₁ Ri R : ℝ)
  (hC : 0 ≤ C) (hA : 0 ≤ A) (hCf : 0 ≤ Cf) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2*gramCost D.frameLower C₀ 1*(Rc+1) ≤ Ri)
  (hbF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : Space → Space →L[ℝ] Space) x‖ ≤ C₀*majorant Rc 0 n)
  (hbF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : Space → Space →L[ℝ] Space) x‖ ≤ C₁*majorant Rc 0 n)
  (hRforcing : sobolevCoefficientRadius ι (4*Ri) ≤ R)
  (hR : 2*forwardSobolevCost ι q D.T C A (forcingCost ι q Ri C₀*Cf) (18*Ri*C₀*C₁) (4*Ri)*
    (sobolevCoefficientRadius ι (4*Ri)+1) ≤ R)
  (hH3 : ∀ t s : Icc (0 : ℝ) D.T, s ≤ t → ∀ x : Space, ‖x‖ ≤ (1/2 : ℝ) →
    ‖((fundamentalPath D.T D.T_pos.le
        (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower)).forward t x).comp
      ((fundamentalPath D.T D.T_pos.le
        (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower)).backward s x)‖ ≤ C*g t/g s)
  (d : ℕ)
  (hforce : ∀ n, block directions q (fun a => pathTranslate P a
    (normalize g hg (includePath P D.support D.support_measurable G.path))) n 0 ≤ Cf*majorant R d n)
  (hinitial : ∀ n, block directions q
    (fun a => translate P a (I.value : CylinderL2 P U)) n 0 ≤ A*majorant R d n)

include hdir hΩ hΩo hsub hΩball hg0 hC hA hCf hRc hC₀ hC₁ hRi hbF hbF₁ hRforcing hR hH3 hforce hinitial

/-- The literal forward packet velocity divided by g, at the input radius. -/
theorem source_velocity_normalized_bound
    (hRframe : sobolevCoefficientRadius ι Rc ≤ R) (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize g hg (includePath P D.support D.support_measurable (G.velocityPath I)))) n 0 ≤
        (3*sobolevCoefficientAmplitude ι q Rc C₀)*majorant R (d+1) n := by
  have he := normalized_full_velocity_eq P D.support D.support_measurable D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower g hg
    (normalize g hg G.path) I.value
  rw [weight_normalize] at he
  change block directions q (fun a => pathTranslate P a
    (normalize g hg (includePath P D.support D.support_measurable
      (velocity P D.support D.support_measurable D.T D.T_pos.le
        D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value)))) n 0 ≤ _
  rw [he]
  exact physical_forward_block_bound P D.T D.T_pos.le D.support D.support_measurable
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower g hg
    (normalize g hg G.path) I.value directions hdir q Ω hΩ D.support_compact hΩo hsub hΩball hg0
    (normalize_orbit_contDiff P g hg _ G.path_orbit) I.orbit C A Cf Rc C₀ C₁ Ri R
    hC hA hCf hRc hC₀ hC₁ hRi
    (fun j => D.frame_spatial_bound j _ (hbF j))
    (fun j => D.frameDerivative_spatial_bound j _ (hbF₁ j))
    hRforcing hRframe hR hH3 d hforce hinitial n

/-- This is A_t/g for the actual raw solution, not a derivative of A/g. -/
theorem source_derivative_normalized_bound (hRone : 1 ≤ R) (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize g hg (includePath P D.support D.support_measurable (G.derivativePath I)))) n 0 ≤
        physicalCost ι q Ri C₀ C₁ Cf 1*majorant R (d+1) n := by
  have he := normalized_full_velocityDerivative_eq P D.support D.support_measurable D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    (normalize g hg G.path) I.value g hg
  rw [weight_normalize] at he
  change block directions q (fun a => pathTranslate P a
    (normalize g hg (includePath P D.support D.support_measurable
      (velocityDerivative P D.support D.support_measurable D.T D.T_pos.le
        D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value)))) n 0 ≤ _
  rw [he]
  exact derivative_forward_block_bound P D.T D.T_pos.le D.support D.support_measurable
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower g hg
    (normalize g hg G.path) I.value directions hdir q Ω hΩ D.support_compact hΩo hsub hΩball hg0
    (normalize_orbit_contDiff P g hg _ G.path_orbit) I.orbit C A Cf Rc C₀ C₁ Ri R
    hC hA hCf hRc hC₀ hC₁ hRi
    (fun j => D.frame_spatial_bound j _ (hbF j))
    (fun j => D.frameDerivative_spatial_bound j _ (hbF₁ j))
    hRforcing hR hH3 d hforce hinitial hRone n

end EulerTransversePacketProvider.Forcing
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# A fixed source budget for the joined transverse inverse

Every hypothesis is a coefficient, time-length, or homogeneous-propagator
bound. The radius guards use unit forcing amplitude and do not depend on
the forcing, its amplitude, its derivative shift, or the recursive grade.
Coercivity is required only on the actual history interval [0,τ].
-/

noncomputable section

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerTransversePacketProvider
  EulerLiftedGradientSpace EulerGevrey EulerParameterWordGevrey EulerFixedEvolutionSobolev
  EulerTransverseFixedSobolev EulerTimeLpGramSobolev EulerTimeLpAccelerationSobolev
  EulerTimeLpGramGevrey EulerSourceCylinderForward EulerSourceCylinderForwardSobolev
  EulerSourceForwardCoefficient EulerLinearFundamentalExistence EulerSourceCylinderTimeBounds
  EulerLinearDuhamel
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (Space →ᵇ U →L[ℝ] U) := inferInstance

variable
  (D : Data U) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (ι : Type*) [Fintype ι] (q : ℕ)

/-- Source-only quantitative data, fixed once for all forcing profiles and grades. -/
structure Budget where
  g : C(Icc (0 : ℝ) (D.T-τ),ℝ)
  positive : ∀ t, 0 < g t
  initial_one : g ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ = 1
  neighborhood : Set Space
  neighborhood_measurable : MeasurableSet neighborhood
  neighborhood_open : IsOpen neighborhood
  support_subset : D.support ⊆ neighborhood
  neighborhood_halfball : ∀ x ∈ neighborhood, ‖x‖ ≤ (1/2 : ℝ)
  Rc : ℝ
  C₀ : ℝ
  C₁ : ℝ
  CH : ℝ
  C : ℝ
  Ri : ℝ
  R : ℝ
  Rc_nonneg : 0 ≤ Rc
  C₀_nonneg : 0 ≤ C₀
  C₁_nonneg : 0 ≤ C₁
  CH_nonneg : 0 ≤ CH
  C_nonneg : 0 ≤ C
  history_length : τ ≤ 1
  frame_bound : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : Space → Space →L[ℝ] Space) x‖ ≤ C₀*majorant Rc 0 n
  frameDerivative_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F₁.field t : Space → Space →L[ℝ] Space) x‖ ≤ C₁*majorant Rc 0 n
  hessian_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (B.H.field t : Space → Space →L[ℝ] Space) x‖ ≤ CH*majorant Rc 0 n
  history_weak :
    2*blockCost ι q τ Rc C₀ C₁ CH (D.initial τ hτ hτT.le).frameLower 1*
      (sobolevCoefficientRadius ι Rc+1) ≤ R
  history_strong :
    2*gramBlockCost ι q (D.initial τ hτ hτT.le).frameLower Rc C₀
      (accelerationBlockAmplitude ι q Rc C₀ C₁ 1 1)*(sobolevCoefficientRadius ι Rc+1) ≤ R
  history_uniform :
    2*gramBlockCost ι q (D.initial τ hτ hτT.le).frameLower Rc C₀
      (accelerationBlockAmplitude ι q Rc C₀ C₁ 1 (traceCost τ))*(sobolevCoefficientRadius ι Rc+1) ≤ R
  forward_inverse : 2*gramCost (D.tail τ hτ.le hτT).frameLower C₀ 1*(Rc+1) ≤ Ri
  forcing_radius : sobolevCoefficientRadius ι (4*Ri) ≤ R
  forward_radius :
    2*forwardSobolevCost ι q (D.T-τ) C (traceCost τ)
      (forcingCost ι q Ri C₀*1) (18*Ri*C₀*C₁) (4*Ri)*(sobolevCoefficientRadius ι (4*Ri)+1) ≤ R
  propagator : ∀ t s : Icc (0 : ℝ) (D.T-τ), s ≤ t → ∀ x : Space, ‖x‖ ≤ (1/2 : ℝ) →
    ‖((fundamentalPath (D.T-τ) (sub_pos.mpr hτT).le
        (sourceGenerator (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
          (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos
          (D.tail τ hτ.le hτT).frame_lower)).forward t x).comp
      ((fundamentalPath (D.T-τ) (sub_pos.mpr hτT).le
        (sourceGenerator (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
          (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos
          (D.tail τ hτ.le hτT).frame_lower)).backward s x)‖ ≤ C*g t/g s

namespace Budget

variable {D τ hτ hτT B ι q} (L : Budget D τ hτ hτT B ι q)

def fullProfile : C(Icc (0 : ℝ) D.T,ℝ) :=
  EulerElapsedTimePathGluing.profile D.T τ hτ.le hτT.le L.g L.initial_one

theorem fullProfile_pos (t : Icc (0 : ℝ) D.T) : 0 < L.fullProfile t :=
  EulerElapsedTimePathGluing.profile_pos D.T τ hτ.le hτT.le L.g L.initial_one L.positive t

theorem radius_bounds : 1 ≤ L.R ∧ sobolevCoefficientRadius ι L.Rc ≤ L.R :=
  weak_radius_bounds ι q τ L.Rc L.C₀ L.C₁ L.CH (D.initial τ hτ hτT.le).frameLower 1 L.R
    hτ.le L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg L.CH_nonneg zero_le_one L.history_weak

def velocityCost : ℝ :=
  3*sobolevCoefficientAmplitude ι q L.Rc L.C₀*traceCost τ+
    3*sobolevCoefficientAmplitude ι q L.Rc L.C₀

def derivativeCost : ℝ :=
  3*sobolevCoefficientAmplitude ι q L.Rc L.C₁*traceCost τ+
    3*sobolevCoefficientAmplitude ι q L.Rc L.C₀+
      physicalCost ι q L.Ri L.C₀ L.C₁ 1 1

end Budget
end EulerTransversePacketJoin
end
end EulerChunkUnit


