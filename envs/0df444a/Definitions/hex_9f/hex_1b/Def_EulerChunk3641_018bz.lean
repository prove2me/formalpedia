-- Prove2me | Definitions.hex_9f.hex_1b.Def_EulerChunk3641_018bz
-- name    : EulerChunk3641_018bz
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:22:44.854509+00:00
-- url     : https://prove2.me/theorems/9f1bc859-8c07-54a8-b1ba-1edbe443db46
-- title:
--   EulerChunk3641_018bz
-- statement:
--   EulerChunk3641_018bz is a chunk of the Euler equation development, importing only the published server module Def_EulerChunk3641_018a. It continues the Euler sequence (POST-SEQUENCE row106, order idx122, pred 018a row105) with pointwise mixed-word Gevrey estimates for the actual common correction, its signed pressure gradient, and its actual time derivative. The unit statements are preserved verbatim from the canonical chunk modulo imports. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018a (job 0b1a00d2 PUBLISHED run481 3rd poll, tid fa2308c1, server sha 06499616); all 121 canonical imports stripped; hog grep zero per keeper; FULL expanded guard ZERO including comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prelude/native_decide/sorry/admit/maxHeartbeats absent, universe-annotation zero); keeper prestage per 018bz-successor metadata COMPLETE (body verbatim, sole L1 Def_EulerChunk3641_018a SERVER); gate481 own olean-deleted rebuild EXIT0 Built 9.0s WALL 10.2s pinned v4.33.1 shared-cache Euler sandbox, FULL64 recomputed fresh == keeper metadata. Never sole-L1 superseded forms.

import Definitions.hex_fa.hex_23.Def_EulerChunk3641_018a

section EulerChunkUnit

/-! Pointwise mixed-word Gevrey estimates for the actual common
correction, its signed pressure gradient, and its actual time derivative. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open Set Finset EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAllOrderCorrectionData
  EulerSobolevGevreyOperators EulerCylinderSobolev EulerMetricTransport
  EulerSobolevPointEvaluation

variable (P : ℝ) [Fact (0 < P)]
  {T : ℝ} {hT : 0 < T} {A : Data P T} (B : Budget P hT A)

/-- The canonical representative of the actual derivative tower is the
same time derivative already selected by the finite PDE construction. -/
theorem Budget.timeDerivativeTower_pointField (t : Icc (0 : ℝ) T) :
    (B.timeDerivativeTower P).pointField t = B.pointTimeDerivative P t := by
  funext x
  rw [(B.timeDerivativeTower P).pointField_eq_high 6 (by omega) t x,
    ← B.source_eq_timeDerivativeTower P 6 le_rfl t,
    ← B.solution_eq_realization P 6 le_rfl]
  rfl

theorem Budget.pointField_wordSum_bound (n : ℕ) (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (B.pointField P t) x‖) ≤
      (sobolevEmbeddingConstant P 3*B.correctionSize P)*(B.reducedRadius P)⁻¹^n*(n.factorial : ℝ)^2 := by
  have h := (B.fieldTower P).pointField_wordSum_gevrey (n+6) 6 n n (by omega) (by omega) le_rfl
    (B.reducedRadius P) (B.correctionSize P) (B.reducedRadius_pos P) t
    (B.fieldTower_reducedNorm P (n+6) n (by omega) t) x
  simpa only [B.correctionTower_pointField P t] using h

theorem Budget.pointPressure_wordSum_bound (n : ℕ) (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (B.pointPressure P t) x‖) ≤
      (sobolevEmbeddingConstant P 3*(B.pressureCost P (n+6) (by omega)*B.delta))*
        (B.reducedRadius P)⁻¹^n*(n.factorial : ℝ)^2 := by
  have h := (B.pressureTower P).pointField_wordSum_gevrey (n+6) 6 n n (by omega) (by omega) le_rfl
    (B.reducedRadius P) (B.pressureCost P (n+6) (by omega)*B.delta) (B.reducedRadius_pos P) t
    (B.pressureTower_reducedNorm_delta P (n+6) (by omega) n (by omega) (n+6) (by omega) t) x
  simpa only [B.pressureTower_pointField P t] using h

theorem Budget.pointTimeDerivative_wordSum_bound (n : ℕ) (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (B.pointTimeDerivative P t) x‖) ≤
      (sobolevEmbeddingConstant P 3*(B.timeDerivativeCost P (n+6) (by omega)*B.delta))*
        (B.reducedRadius P)⁻¹^n*(n.factorial : ℝ)^2 := by
  have h := (B.timeDerivativeTower P).pointField_wordSum_gevrey (n+6) 6 n n (by omega) (by omega) le_rfl
    (B.reducedRadius P) (B.timeDerivativeCost P (n+6) (by omega)*B.delta) (B.reducedRadius_pos P) t
    (B.timeDerivativeTower_reducedNorm_delta P (n+6) (by omega) n (by omega) (n+6) (by omega) t) x
  simpa only [B.timeDerivativeTower_pointField P t] using h

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! The smaller-radius estimates also retain the actual residual envelope. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open Set Finset EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAllOrderCorrectionData
  EulerCorrectionOperators EulerGevreyMetricEstimate EulerSobolevGevreyOperators
  EulerGevreyRadiusReduction EulerGevreyCorrectionSourceBounds

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The quantitative envelope delivered by the actual finite solver. -/
def Budget.residualEnvelope (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q)
    (t : Icc (0 : ℝ) T) : ℝ :=
  2*(B.spatial q hq).full.residual*Real.exp (3*B.growthCoefficient*t.val)

theorem Budget.residualEnvelope_nonneg (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    0 ≤ B.residualEnvelope period q hq t := by
  have h := (B.spatial q hq).full.residual_pos
  unfold Budget.residualEnvelope
  positivity

theorem Budget.residualEnvelope_le_target (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    B.residualEnvelope period q hq t ≤ B.delta/2 := by
  have hg : 0 ≤ 3*B.growthCoefficient := by have := B.growth_pos period; positivity
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hg)
  exact (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*(B.spatial q hq).full.residual by have := (B.spatial q hq).full.residual_pos; positivity)).trans
      (B.small q hq)

/-- Both the correction and its genuine first spatial derivatives retain
the quantitative residual bound at the fixed smaller radius. -/
theorem Budget.fieldTower_reducedNorms_residual (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (N : ℕ) (hNq : N+6 ≤ q)
    (s : ℕ) (hs : N+6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.reducedRadius period) ((B.fieldTower period).realization s t) ≤
        metricAmplification B.metric.c*B.residualEnvelope period q hq t ∧
    (∑ i : Fin 4, weightedNorm period 6 N (B.reducedRadius period)
        (derivativeOperator period s i ((B.fieldTower period).realization (s+1) t))) ≤
        (8/B.initialRadius)*(metricAmplification B.metric.c*B.residualEnvelope period q hq t) := by
  have hR := (B.spatial q hq).full.radius_pos t
  have hrR : B.reducedRadius period ≤ B.radius t := by
    have h := B.reducedRadius_le_half period t
    linarith
  have hfrac : 4/B.radius t ≤ 8/B.initialRadius := by
    apply (div_le_div_iff₀ hR B.radius_pos).mpr
    linarith [(B.radius_bounds period t).1]
  have hE : 0 ≤ metricAmplification B.metric.c*B.residualEnvelope period q hq t :=
    mul_nonneg (zero_le_one.trans (metricAmplification_one_le B.metric.c_pos))
      (B.residualEnvelope_nonneg period q hq t)
  constructor
  · exact (weightedNorm_mono_radius period 6 N (B.reducedRadius_pos period).le hrR _).trans
      (B.fieldTower_weightedNorm_residual period q hq N (by omega) (by omega) s hs t)
  · calc
      _ ≤ ∑ i : Fin 4, weightedNorm period 6 N (B.radius t/2)
          (derivativeOperator period s i ((B.fieldTower period).realization (s+1) t)) :=
        sum_le_sum fun i _ => weightedNorm_mono_radius period 6 N
          (B.reducedRadius_pos period).le (B.reducedRadius_le_half period t) _
      _ ≤ (4/B.radius t)*weightedNorm period 6 (N+1) (B.radius t)
          ((B.fieldTower period).realization (s+1) t) :=
        weightedNorm_derivative_half period 6 N hs (B.radius t) hR _
      _ ≤ (4/B.radius t)*(metricAmplification B.metric.c*B.residualEnvelope period q hq t) :=
        mul_le_mul_of_nonneg_left
          (B.fieldTower_weightedNorm_residual period q hq (N+1) (by omega) (by omega) (s+1) (by omega) t)
          (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hfrac hE

/-- The fixed polynomial cost when the solver's residual envelope is retained. -/
def Budget.residualSourceCost (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) : ℝ :=
  let S := (B.spatial q hq).full
  sourceBound period S.B0 S.B1 S.A0 S.A2 1
    (metricAmplification B.metric.c) ((8/B.initialRadius)*metricAmplification B.metric.c)

private theorem sourceBound_residual (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    let S := (B.spatial q hq).full
    sourceBound period S.B0 S.B1 S.A0 S.A2 S.residual
        (metricAmplification B.metric.c*B.residualEnvelope period q hq t)
        ((8/B.initialRadius)*(metricAmplification B.metric.c*B.residualEnvelope period q hq t)) ≤
      B.residualSourceCost period q hq*B.residualEnvelope period q hq t := by
  have hμ : 0 ≤ metricAmplification B.metric.c := zero_le_one.trans (metricAmplification_one_le B.metric.c_pos)
  have hDE := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) B.radius_pos.le) hμ
  have he := B.residualEnvelope_nonneg period q hq t
  have he1 : B.residualEnvelope period q hq t ≤ 1 :=
    (B.residualEnvelope_le_target period q hq t).trans (by have := B.delta_le_one; linarith)
  have hG := (B.growth_pos period).le
  have ht0 := t.property.1
  have hexp : 1 ≤ Real.exp (3*B.growthCoefficient*t.val) := Real.one_le_exp_iff.mpr (by positivity)
  have hr0 := (B.spatial q hq).full.residual_pos.le
  have hr : (B.spatial q hq).full.residual ≤ B.residualEnvelope period q hq t := by
    have hm := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2*(B.spatial q hq).full.residual by positivity)
    dsimp [Budget.residualEnvelope]
    linarith
  have h := sourceBound_scaling period (B0 := (B.spatial q hq).full.B0)
    (B1 := (B.spatial q hq).full.B1) (A0 := (B.spatial q hq).full.A0)
    (B.spatial q hq).full.A2_nonneg hμ hDE he he1 hr
  convert h using 1
  · congr 1 <;> ring
  · rfl

/-- The constructed pressure and actual time derivative satisfy the
sharper residual-envelope estimates, without assuming either bound. -/
theorem Budget.pressure_time_reducedNorms_residual (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (N : ℕ) (hNq : N+6 ≤ q)
    (s : ℕ) (hs : N+6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.reducedRadius period) ((B.pressureTower period).realization s t) ≤
        (2*(B.spatial q hq).full.M*B.residualSourceCost period q hq)*B.residualEnvelope period q hq t ∧
    weightedNorm period 6 N (B.reducedRadius period) ((B.timeDerivativeTower period).realization s t) ≤
        ((1+2*(B.spatial q hq).full.M*(448*(B.spatial q hq).full.B+1))*
          B.residualSourceCost period q hq)*B.residualEnvelope period q hq t := by
  have hrR : B.reducedRadius period ≤ B.radius t := by
    have h := B.reducedRadius_le_half period t
    have hp := (B.spatial q hq).full.radius_pos t
    linarith
  have he := (B.fieldTower_reducedNorms_residual period q hq N hNq (q+3) (by omega) t).1
  have hde := (B.fieldTower_reducedNorms_residual period q hq N hNq (q+2) (by omega) t).2
  have hcost := sourceBound_residual period B q hq t
  have hM := zero_le_one.trans (B.spatial q hq).full.M_one_le
  have hB := (B.spatial q hq).full.B_nonneg
  have hp := pressure_smallerRadius_bound period (B.spatial q hq).full N (by omega) (by omega)
    t (B.reducedRadius period) (B.reducedRadius_pos period) hrR _ _ _ he hde
  have ht := timeSource_smallerRadius_bound period (B.spatial q hq).full N (by omega) (by omega)
    t (B.reducedRadius period) (B.reducedRadius_pos period) hrR _ _ _ he hde
  have hp' := hp.trans (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 2*(B.spatial q hq).full.M))
  have ht' := ht.trans (mul_le_mul_of_nonneg_left hcost
    (by positivity : 0 ≤ 1+2*(B.spatial q hq).full.M*(448*(B.spatial q hq).full.B+1)))
  change weightedNorm period 6 N (B.reducedRadius period)
    ((A.atOrder period (q+2)).pressure period (by omega) t
      ((B.fieldTower period).realization (q+3) t)) ≤ _ at hp'
  rw [← B.solution_eq_realization period (q+2) (by omega), B.pressure_eq_realization] at hp'
  change weightedNorm period 6 N (B.reducedRadius period)
    (((A.atOrder period (q+2)).coefficients period (by omega)).apply t
      ((B.fieldTower period).realization (q+3) t)) ≤ _ at ht'
  rw [B.source_eq_timeDerivativeTower period (q+2) (by omega)] at ht'
  constructor
  · rw [weightedNorm_unique period 6 N (B.reducedRadius period) _
      ((B.pressureTower period).realization (q+2) t)
      (by rw [(B.pressureTower period).value_eq, (B.pressureTower period).value_eq]) hs (by omega)]
    exact hp'.trans_eq (by ring)
  · rw [weightedNorm_unique period 6 N (B.reducedRadius period) _
      ((B.timeDerivativeTower period).realization (q+2) t)
      (by rw [(B.timeDerivativeTower period).value_eq, (B.timeDerivativeTower period).value_eq]) hs (by omega)]
    exact ht'.trans_eq (by ring)

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Source (21) controls actual ordered physical-label derivatives in a fixed
Sobolev norm.  This file converts those genuine L² blocks to uniform spatial
coefficient bounds.  The embedding constant is independent of the external
order; only the one derivative from displacement to deformation enlarges
the coefficient radius. -/

noncomputable section

namespace EulerPacketParentLabelBounds

open Set MeasureTheory Finset ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanSmoothRepresentative EulerMeanClassicalWordBounds
  EulerParameterWordGevrey EulerSobolevPointEvaluation EulerCylinderSobolevSpace EulerGevrey
  EulerOperatorGevreyCalculus
open scoped ContDiff

def direction (i : Fin 3) : Space := EuclideanSpace.single i 1

def embeddingCost : ℝ := sobolevEmbeddingConstant 1 3

theorem embeddingCost_nonneg : 0 ≤ embeddingCost :=
  sobolevEmbeddingConstant_nonneg 1 3

theorem tensor_le_wordSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Space → V) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ wordSum direction f n x :=
  EulerSobolevDerivativeNorm.multilinear_norm_le_coordinate_sum 3 n _

theorem representative_norm_le_base (u : L2) (hu : SmoothOrbit u) (q : ℕ)
    (hq : 3 ≤ q) (x : Space) :
    ‖representative u hu x‖ ≤
      embeddingCost*baseSize direction q (fun a : Space => translation a u) 0 := by
  apply (EulerMeanSmoothRepresentative.representative_bound u hu x).trans
  apply mul_le_mul_of_nonneg_left _ embeddingCost_nonneg
  apply le_trans _ (baseSize_mono direction _ 0 hq)
  exact sum_le_sum (fun k _ => tensor_le_wordSum (fun a : Space => translation a u) k 0)

/-- Fixed H³ evaluation is applied after each external word, without a
tensor-coordinate norm equivalence depending on the word length. -/
theorem representative_tensor_le_block (u : L2) (hu : SmoothOrbit u)
    (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (representative u hu) x‖ ≤
      embeddingCost*block direction q (fun a : Space => translation a u) n 0 := by
  apply (tensor_le_wordSum (representative u hu) n x).trans
  unfold wordSum block
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  rw [representative_word direction u hu w x]
  have h := representative_norm_le_base (ordinaryWord direction u w)
    (ordinaryWord_smooth direction u hu w) q hq x
  have he : (fun a : Space => translation a (ordinaryWord direction u w)) =
      wordDerivative direction (fun a : Space => translation a u) w :=
    funext (ordinaryWord_translation direction u hu w)
  rw [he] at h
  exact h

/-- The bound applies to the actual continuous representative, not merely
to a field chosen by the Sobolev reconstruction. -/
theorem field_tensor_le_block (u : L2) (hu : SmoothOrbit u)
    (f : Space → Space) (hf : Continuous f) (hrep : (u : Space → Space) =ᵐ[volume] f)
    (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n f x‖ ≤
      embeddingCost*block direction q (fun a : Space => translation a u) n 0 := by
  have he := representative_unique u hu f hf hrep
  rw [← he]
  exact representative_tensor_le_block u hu q hq n x

theorem field_tensor_gevrey (u : L2) (hu : SmoothOrbit u)
    (f : Space → Space) (hf : Continuous f) (hrep : (u : Space → Space) =ᵐ[volume] f)
    (q : ℕ) (hq : 3 ≤ q) (R A : ℝ)
    (hb : ∀ n, block direction q (fun a : Space => translation a u) n 0 ≤ A*majorant R 0 n)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (embeddingCost*A)*majorant R 0 n :=
  (field_tensor_le_block u hu f hf hrep q hq n x).trans
    ((mul_le_mul_of_nonneg_left (hb n) embeddingCost_nonneg).trans_eq (by ring))

/-- Differentiating the parent particle map once costs a fixed coefficient
radius factor four and a single polynomial amplitude factor R. -/
theorem gradient_gevrey (u : L2) (hu : SmoothOrbit u)
    (f : Space → Space) (hf : Continuous f) (hrep : (u : Space → Space) =ᵐ[volume] f)
    (q : ℕ) (hq : 3 ≤ q) (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hb : ∀ n, block direction q (fun a : Space => translation a u) n 0 ≤ A*majorant R 0 n)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fderiv ℝ f) x‖ ≤ (embeddingCost*A*R)*majorant (4*R) 0 n := by
  rw [norm_iteratedFDeriv_fderiv]
  have h := field_tensor_gevrey u hu f hf hrep q hq R A hb (n+1) x
  have hs := majorant_one_le_radius_four R hR n
  change majorant R 0 (n+1) ≤ R*majorant (4*R) 0 n at hs
  exact h.trans ((mul_le_mul_of_nonneg_left hs (mul_nonneg embeddingCost_nonneg hA)).trans_eq (by ring))

/-- Label normalization by a contraction does not enlarge positive spatial
derivatives.  This applies to the source scaling a=ℓ y. -/
theorem gradient_scaled_gevrey (u : L2) (hu : SmoothOrbit u)
    (f : Space → Space) (hf : ContDiff ℝ ∞ f) (hrep : (u : Space → Space) =ᵐ[volume] f)
    (q : ℕ) (hq : 3 ≤ q) (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hb : ∀ n, block direction q (fun a : Space => translation a u) n 0 ≤ A*majorant R 0 n)
    (L : Space →L[ℝ] Space) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f (L y)) x‖ ≤
      (embeddingCost*A*R)*majorant (4*R) 0 n := by
  change ‖iteratedFDeriv ℝ n (fderiv ℝ f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (hf.fderiv_right (m := ∞) (by simp)) x (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))]
  have hc := (iteratedFDeriv ℝ n (fderiv ℝ f) (L x)).norm_compContinuousLinearMap_le
    (fun _ : Fin n => L)
  simp only [prod_const,card_univ,Fintype.card_fin] at hc
  apply hc.trans
  apply le_trans _ (gradient_gevrey u hu f hf.continuous hrep q hq R A hR hA hb n (L x))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg L) hL)
    (norm_nonneg (iteratedFDeriv ℝ n (fderiv ℝ f) (L x)))

/-- The actual deformation is identity plus the derivative of the L²
displacement.  The identity is kept out of the spatial L² datum. -/
theorem deformation_scaled_gevrey (u : L2) (hu : SmoothOrbit u)
    (f : Space → Space) (hf : ContDiff ℝ ∞ f) (hrep : (u : Space → Space) =ᵐ[volume] f)
    (q : ℕ) (hq : 3 ≤ q) (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hb : ∀ n, block direction q (fun a : Space => translation a u) n 0 ≤ A*majorant R 0 n)
    (L : Space →L[ℝ] Space) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y => ContinuousLinearMap.id ℝ Space+fderiv ℝ f (L y)) x‖ ≤
      (1+embeddingCost*A*R)*majorant (4*R) 0 n :=
  add_bound (fun _ : Space => ContinuousLinearMap.id ℝ Space) (fun y => fderiv ℝ f (L y))
    contDiff_const ((hf.fderiv_right (m := ∞) (by simp)).comp L.contDiff)
    (4*R) 1 (embeddingCost*A*R) 0
    (const_bound (ContinuousLinearMap.id ℝ Space) (4*R) 1 (by positivity) norm_id_le)
    (gradient_scaled_gevrey u hu f hf hrep q hq R A hR hA hb L hL) n x

end EulerPacketParentLabelBounds
end
end EulerChunkUnit

section EulerChunkUnit

/-! A determinant-one three-dimensional matrix has a quadratic inverse.
This realizes the cofactor as an actual bounded bilinear map; its estimates
therefore require no derivatives or norm bounds for a separately given inverse. -/

noncomputable section

namespace EulerPacketCofactor

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerPacketPiola
  EulerPacketCrossProduct EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

abbrev EndSpace := Space →L[ℝ] Space

private local instance : NormedAddCommGroup EndSpace := inferInstance
private local instance : NormedSpace ℝ EndSpace := inferInstance
private local instance : NormedAddCommGroup (EndSpace →L[ℝ] EndSpace) := inferInstance
private local instance : NormedSpace ℝ (EndSpace →L[ℝ] EndSpace) := inferInstance
private local instance : NormedAddCommGroup (EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace) := inferInstance
private local instance : NormedSpace ℝ (EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace) := inferInstance

def basis (i : Fin 3) : Space := EuclideanSpace.single i 1

@[simp] theorem basis_norm (i : Fin 3) : ‖basis i‖ = 1 := by
  simp [basis]

def rowLinear (i : Fin 3) : Space →ₗ[ℝ] EndSpace where
  toFun a := (innerSL ℝ a).smulRight (basis i)
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_left, add_apply, add_smul]
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_left, RingHom.id_apply, smul_apply, smul_smul]

theorem rowLinear_norm (i : Fin 3) (a : Space) : ‖rowLinear i a‖ ≤ ‖a‖ := by
  apply opNorm_le_bound _ (norm_nonneg a)
  intro v
  change ‖(inner ℝ a v) • basis i‖ ≤ ‖a‖*‖v‖
  rw [norm_smul,basis_norm,mul_one,Real.norm_eq_abs]
  exact abs_real_inner_le_norm a v

def rowOperator (i : Fin 3) : Space →L[ℝ] EndSpace :=
  (rowLinear i).mkContinuous 1 (fun a => by simpa only [one_mul] using rowLinear_norm i a)

@[simp] theorem rowOperator_apply (i : Fin 3) (a v : Space) :
    rowOperator i a v = (inner ℝ a v) • basis i := rfl

theorem rowOperator_norm (i : Fin 3) (a : Space) : ‖rowOperator i a‖ ≤ ‖a‖ :=
  rowLinear_norm i a

def cofactorValue (A B : EndSpace) : EndSpace :=
  rowOperator 0 (crossOperator (A (basis 1)) (B (basis 2)))+
  rowOperator 1 (crossOperator (A (basis 2)) (B (basis 0)))+
  rowOperator 2 (crossOperator (A (basis 0)) (B (basis 1)))

def cofactorLinear : EndSpace →ₗ[ℝ] EndSpace →ₗ[ℝ] EndSpace where
  toFun A :=
    { toFun := cofactorValue A
      map_add' B C := by
        simp only [cofactorValue,add_apply,map_add]
        abel
      map_smul' c B := by
        simp only [cofactorValue,smul_apply,map_smul,smul_add,RingHom.id_apply] }
  map_add' A B := by
    apply LinearMap.ext
    intro C
    change cofactorValue (A+B) C = cofactorValue A C+cofactorValue B C
    simp only [cofactorValue,add_apply,map_add]
    abel
  map_smul' c A := by
    apply LinearMap.ext
    intro B
    change cofactorValue (c • A) B = c • cofactorValue A B
    simp only [cofactorValue,smul_apply,map_smul,smul_add]

theorem cofactorValue_norm (A B : EndSpace) : ‖cofactorValue A B‖ ≤ 3*‖A‖*‖B‖ := by
  have h (i j k : Fin 3) :
      ‖rowOperator i (crossOperator (A (basis j)) (B (basis k)))‖ ≤ ‖A‖*‖B‖ := by
    apply (rowOperator_norm i _).trans
    change ‖cross (A (basis j)) (B (basis k))‖ ≤ ‖A‖*‖B‖
    exact (cross_norm_le _ _).trans (mul_le_mul
      (by simpa only [basis_norm,mul_one] using A.le_opNorm (basis j))
      (by simpa only [basis_norm,mul_one] using B.le_opNorm (basis k))
      (norm_nonneg _) (norm_nonneg A))
  calc
    ‖cofactorValue A B‖ ≤
        ‖rowOperator 0 (crossOperator (A (basis 1)) (B (basis 2)))‖+
        ‖rowOperator 1 (crossOperator (A (basis 2)) (B (basis 0)))‖+
        ‖rowOperator 2 (crossOperator (A (basis 0)) (B (basis 1)))‖ := norm_add₃_le
    _ ≤ 3*‖A‖*‖B‖ := by nlinarith [h 0 1 2,h 1 2 0,h 2 0 1]

def cofactorBilinear : EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace :=
  cofactorLinear.mkContinuous₂ 3 cofactorValue_norm

@[simp] theorem cofactorBilinear_apply (A B : EndSpace) : cofactorBilinear A B = cofactorValue A B := rfl

theorem cofactorBilinear_norm : ‖cofactorBilinear‖ ≤ 3 :=
  cofactorLinear.mkContinuous₂_norm_le (by norm_num) cofactorValue_norm

def adjugate (A : EndSpace) : EndSpace := cofactorBilinear A A

theorem adjugate_norm (A : EndSpace) : ‖adjugate A‖ ≤ 3*‖A‖^2 := by
  change ‖cofactorValue A A‖ ≤ 3*‖A‖^2
  simpa only [pow_two,mul_assoc] using cofactorValue_norm A A

theorem operatorMatrix_adjugate (A : EndSpace) :
    operatorMatrix (adjugate A) = (operatorMatrix A).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [operatorMatrix,adjugate,cofactorValue,rowOperator_apply,
      crossLeft_apply,cross,basis,EuclideanSpace.inner_single_right,
      cross_apply,Matrix.adjugate_fin_three,Matrix.cons_val_two] <;> ring

theorem operatorMatrix_injective : Function.Injective operatorMatrix := by
  intro A B h
  apply ContinuousLinearMap.ext
  intro v
  ext i
  rw [operatorMatrix_apply,operatorMatrix_apply,h]

theorem adjugate_comp (A : EndSpace) (hdet : (operatorMatrix A).det = 1) :
    (adjugate A).comp A = ContinuousLinearMap.id ℝ Space := by
  apply operatorMatrix_injective
  rw [operatorMatrix_comp,operatorMatrix_adjugate,Matrix.adjugate_mul,hdet,
    one_smul,operatorMatrix_id]

theorem comp_adjugate (A : EndSpace) (hdet : (operatorMatrix A).det = 1) :
    A.comp (adjugate A) = ContinuousLinearMap.id ℝ Space := by
  apply operatorMatrix_injective
  rw [operatorMatrix_comp,operatorMatrix_adjugate,Matrix.mul_adjugate,hdet,
    one_smul,operatorMatrix_id]

theorem inverse_eq_adjugate (A I : EndSpace) (hdet : (operatorMatrix A).det = 1)
    (hI : ∀ v, I (A v) = v) : I = adjugate A := by
  apply ContinuousLinearMap.ext
  intro v
  have hAv : A (adjugate A v) = v := congrArg (fun L : EndSpace => L v) (comp_adjugate A hdet)
  calc
    I v = I (A (adjugate A v)) := by rw [hAv]
    _ = adjugate A v := hI _

end EulerPacketCofactor
end
end EulerChunkUnit

section EulerChunkUnit

/-! Polynomial Gevrey bounds for the actual inverse, strain and curvature
recovered from a determinant-one deformation and its first two time jets. -/

noncomputable section

namespace EulerPacketCofactor

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerPacketPiola
  EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

private local instance : NormedAddCommGroup EndSpace := inferInstance
private local instance : NormedSpace ℝ EndSpace := inferInstance
private local instance : NormedAddCommGroup (EndSpace →L[ℝ] EndSpace) := inferInstance
private local instance : NormedSpace ℝ (EndSpace →L[ℝ] EndSpace) := inferInstance
private local instance : NormedAddCommGroup (EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace) := inferInstance
private local instance : NormedSpace ℝ (EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace) := inferInstance

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem adjugate_contDiff (F : P → EndSpace) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => adjugate (F x)) :=
  (cofactorBilinear.contDiff.comp hF).clm_apply hF

theorem adjugate_bound (F : P → EndSpace) (hF : ContDiff ℝ ∞ F)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C*majorant R 0 n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => adjugate (F y)) x‖ ≤ (9*C^2)*majorant R 0 n := by
  have hp := sequence_product_majorant R C C hR hC hC 0 0
    (fun k => ‖iteratedFDeriv ℝ k F x‖) (fun k => ‖iteratedFDeriv ℝ k F x‖)
    (fun k => by simpa only [abs_norm] using hFb k x)
    (fun k => by simpa only [abs_norm] using hFb k x) n
  have hs : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*
      ‖iteratedFDeriv ℝ i F x‖*‖iteratedFDeriv ℝ (n-i) F x‖) ≤
      (3*C*C)*majorant R 0 n := (le_abs_self _).trans (by simpa only [zero_add] using hp)
  calc
    _ ≤ ‖cofactorBilinear‖*(∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*
        ‖iteratedFDeriv ℝ i F x‖*‖iteratedFDeriv ℝ (n-i) F x‖) :=
      cofactorBilinear.norm_iteratedFDeriv_le_of_bilinear hF hF x ENat.LEInfty.out
    _ ≤ ‖cofactorBilinear‖*((3*C*C)*majorant R 0 n) :=
      mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ ≤ 3*((3*C*C)*majorant R 0 n) :=
      mul_le_mul_of_nonneg_right cofactorBilinear_norm
        (mul_nonneg (by positivity) (majorant_nonneg R hR 0 n))
    _ = (9*C^2)*majorant R 0 n := by ring

theorem inverse_contDiff (F I : P → EndSpace) (hF : ContDiff ℝ ∞ F)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (hI : ∀ x v, I x (F x v) = v) : ContDiff ℝ ∞ I := by
  have he : I = fun x => adjugate (F x) :=
    funext (fun x => inverse_eq_adjugate (F x) (I x) (hdet x) (hI x))
  rw [he]
  exact adjugate_contDiff F hF

theorem inverse_bound (F I : P → EndSpace) (hF : ContDiff ℝ ∞ F)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (hI : ∀ x v, I x (F x v) = v)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C*majorant R 0 n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n I x‖ ≤ (9*C^2)*majorant R 0 n := by
  have he : I = fun x => adjugate (F x) :=
    funext (fun x => inverse_eq_adjugate (F x) (I x) (hdet x) (hI x))
  rw [he]
  exact adjugate_bound F hF R C hR hC hFb n x

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem recovered_strain_eq (F F₁ M : P → EndSpace)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (h₁ : ∀ x v, F₁ x v = M x (F x v)) :
    M = fun x => (F₁ x).comp (adjugate (F x)) := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  have hv : F x (adjugate (F x) v) = v :=
    congrArg (fun L : EndSpace => L v) (comp_adjugate (F x) (hdet x))
  change M x v = F₁ x (adjugate (F x) v)
  rw [h₁,hv]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem recovered_curvature_eq (F F₂ H : P → EndSpace)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (h₂ : ∀ x v, F₂ x v = -(H x (F x v))) :
    H = fun x => -((F₂ x).comp (adjugate (F x))) := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  have hv : F x (adjugate (F x) v) = v :=
    congrArg (fun L : EndSpace => L v) (comp_adjugate (F x) (hdet x))
  change H x v = -(F₂ x (adjugate (F x) v))
  rw [h₂,hv,neg_neg]

theorem strain_bound (F F₁ M : P → EndSpace)
    (hF : ContDiff ℝ ∞ F) (hF₁ : ContDiff ℝ ∞ F₁)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (h₁ : ∀ x v, F₁ x v = M x (F x v))
    (R C C₁ : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C*majorant R 0 n)
    (hF₁b : ∀ n x, ‖iteratedFDeriv ℝ n F₁ x‖ ≤ C₁*majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n M x‖ ≤ (27*C^2*C₁)*majorant R 0 n := by
  rw [recovered_strain_eq F F₁ M hdet h₁]
  have h := clm_comp_bound F₁ (fun y => adjugate (F y)) hF₁ (adjugate_contDiff F hF)
    R C₁ (9*C^2) hR hC₁ (by positivity) 0 0 hF₁b
    (adjugate_bound F hF R C hR hC hFb) n x
  exact h.trans_eq (by rw [zero_add]; ring)

theorem curvature_bound (F F₂ H : P → EndSpace)
    (hF : ContDiff ℝ ∞ F) (hF₂ : ContDiff ℝ ∞ F₂)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (h₂ : ∀ x v, F₂ x v = -(H x (F x v)))
    (R C C₂ : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C*majorant R 0 n)
    (hF₂b : ∀ n x, ‖iteratedFDeriv ℝ n F₂ x‖ ≤ C₂*majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n H x‖ ≤ (27*C^2*C₂)*majorant R 0 n := by
  rw [recovered_curvature_eq F F₂ H hdet h₂]
  have h := neg_bound (fun y => (F₂ y).comp (adjugate (F y))) R (3*C₂*(9*C^2)) 0
    (fun n x => by
      simpa only [zero_add] using clm_comp_bound F₂ (fun y => adjugate (F y))
        hF₂ (adjugate_contDiff F hF) R C₂ (9*C^2) hR hC₂ (by positivity) 0 0 hF₂b
        (adjugate_bound F hF R C hR hC hFb) n x) n x
  exact h.trans_eq (by ring)

end EulerPacketCofactor
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual parent deformation supplies inverse and strain bounds with
polynomial constants.  Determinant one removes any inverse-derivative input. -/

noncomputable section

namespace EulerPacketCofactor

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerPacketPiola
  EulerGevrey
open scoped ContDiff BoundedContinuousFunction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup EndSpace := inferInstance
private local instance : NormedSpace ℝ EndSpace := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ EndSpace) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ EndSpace) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →ᵇ EndSpace) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →ᵇ EndSpace) := inferInstance

theorem coefficientPath_norm_le (F : SmoothCoefficientPath K EndSpace)
    (C : ℝ) (hC : 0 ≤ C) (hF : ∀ t x, ‖F.field t x‖ ≤ C) : ‖F.field‖ ≤ C :=
  (ContinuousMap.norm_le F.field hC).2 (fun t => (BoundedContinuousFunction.norm_le hC).2 (hF t))

theorem coefficientPath_norm_le_of_gevrey (F : SmoothCoefficientPath K EndSpace)
    (R C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : Space → EndSpace) x‖ ≤ C*majorant R 0 n) :
    ‖F.field‖ ≤ C := by
  apply coefficientPath_norm_le F C hC
  intro t x
  simpa only [norm_iteratedFDeriv_zero,majorant,Nat.zero_add,Nat.factorial_zero,
    Nat.cast_one,pow_zero,mul_one,one_pow] using hF 0 t x

theorem coefficientInverse_norm_le (F : SmoothCoefficientPath K EndSpace)
    (I : C(K,Space →ᵇ EndSpace))
    (hdet : ∀ t x, (operatorMatrix (F.field t x)).det = 1)
    (hI : ∀ t x v, I t x (F.field t x v) = v)
    (C : ℝ) (_hC : 0 ≤ C) (hF : ∀ t x, ‖F.field t x‖ ≤ C) :
    ‖I‖ ≤ 3*C^2 := by
  apply (ContinuousMap.norm_le I (by positivity)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  rw [inverse_eq_adjugate (F.field t x) (I t x) (hdet t x) (hI t x)]
  exact (adjugate_norm _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF t x) 2) (by norm_num))

theorem coefficientInverse_bound (F : SmoothCoefficientPath K EndSpace)
    (I : C(K,Space →ᵇ EndSpace))
    (hdet : ∀ t x, (operatorMatrix (F.field t x)).det = 1)
    (hI : ∀ t x v, I t x (F.field t x v) = v)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : Space → EndSpace) x‖ ≤ C*majorant R 0 n)
    (n : ℕ) (t : K) (x : Space) :
    ‖iteratedFDeriv ℝ n (I t : Space → EndSpace) x‖ ≤ (9*C^2)*majorant R 0 n :=
  inverse_bound (F.field t) (I t) (F.smooth t) (hdet t) (hI t)
    R C hR hC (fun n x => hF n t x) n x

theorem coefficientStrain_bound (F F₁ M : SmoothCoefficientPath K EndSpace)
    (hdet : ∀ t x, (operatorMatrix (F.field t x)).det = 1)
    (h₁ : ∀ t x v, F₁.field t x v = M.field t x (F.field t x v))
    (R C C₁ : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : Space → EndSpace) x‖ ≤ C*majorant R 0 n)
    (hF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (F₁.field t : Space → EndSpace) x‖ ≤ C₁*majorant R 0 n)
    (n : ℕ) (t : K) (x : Space) :
    ‖iteratedFDeriv ℝ n (M.field t : Space → EndSpace) x‖ ≤ (27*C^2*C₁)*majorant R 0 n :=
  strain_bound (F.field t) (F₁.field t) (M.field t) (F.smooth t) (F₁.smooth t)
    (hdet t) (h₁ t) R C C₁ hR hC hC₁ (fun n x => hF n t x) (fun n x => hF₁ n t x) n x

theorem coefficientCurvature_bound (F F₂ H : SmoothCoefficientPath K EndSpace)
    (hdet : ∀ t x, (operatorMatrix (F.field t x)).det = 1)
    (h₂ : ∀ t x v, F₂.field t x v = -(H.field t x (F.field t x v)))
    (R C C₂ : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : Space → EndSpace) x‖ ≤ C*majorant R 0 n)
    (hF₂ : ∀ n t x, ‖iteratedFDeriv ℝ n (F₂.field t : Space → EndSpace) x‖ ≤ C₂*majorant R 0 n)
    (n : ℕ) (t : K) (x : Space) :
    ‖iteratedFDeriv ℝ n (H.field t : Space → EndSpace) x‖ ≤ (27*C^2*C₂)*majorant R 0 n :=
  curvature_bound (F.field t) (F₂.field t) (H.field t) (F.smooth t) (F₂.smooth t)
    (hdet t) (h₂ t) R C C₂ hR hC hC₂ (fun n x => hF n t x) (fun n x => hF₂ n t x) n x

end EulerPacketCofactor

namespace EulerTransversePacketProvider.Data

open Set EulerSmoothLimit EulerPacketCofactor EulerPacketPiola
open scoped BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

theorem inverseBound_le_of_frame (C : ℝ) (hC : 0 ≤ C)
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
    (hF : ∀ t x, ‖D.F.field t x‖ ≤ C) : D.inverseBound ≤ 1+3*C^2 := by
  change 1+‖D.FInv.field‖ ≤ 1+3*C^2
  exact add_le_add le_rfl (coefficientInverse_norm_le D.F D.FInv.field hdet D.inverse_left C hC hF)

theorem frameBound_le_of_frame (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ t x, ‖D.F.field t x‖ ≤ C) : D.frameBound ≤ 1+C := by
  change 1+‖D.F.field‖ ≤ 1+C
  exact add_le_add le_rfl (coefficientPath_norm_le D.F C hC hF)

theorem frameLower_inv_le_of_frame (C : ℝ) (hC : 0 ≤ C)
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
    (hF : ∀ t x, ‖D.F.field t x‖ ≤ C) : D.frameLower⁻¹ ≤ (1+3*C^2)^2 := by
  change (D.inverseBound⁻¹^2)⁻¹ ≤ _
  rw [← inv_pow,inv_inv]
  exact pow_le_pow_left₀ D.inverseBound_pos.le (D.inverseBound_le_of_frame C hC hdet hF) 2

theorem normalLower_inv_le_of_frame (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ t x, ‖D.F.field t x‖ ≤ C) : D.normalLower⁻¹ ≤ (1+C)^2 := by
  change (D.frameBound⁻¹^2)⁻¹ ≤ _
  rw [← inv_pow,inv_inv]
  exact pow_le_pow_left₀ D.frameBound_pos.le (D.frameBound_le_of_frame C hC hF) 2

end EulerTransversePacketProvider.Data
end
end EulerChunkUnit


