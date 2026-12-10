-- Prove2me | Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
-- name    : EulerChunk3641_007d
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T04:32:46.179225+00:00
-- url     : https://prove2.me/theorems/a53d8152-2697-5d04-a9c9-88bff4eaa008
-- title:
--   Euler blowup chunk 007d (#3641)
-- statement:
--   Chunk 007d of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_23.hex_26.Def_EulerChunk3641_005
import Definitions.hex_bc.hex_28.Def_EulerChunk3641_006
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
section EulerChunkUnit

/-! Canonical smooth pressure reconstruction for the generic finite-solution assembly. -/

noncomputable section

namespace EulerCorrectionAssembly

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAllOrderCorrectionData
  EulerMetricTransport EulerSmoothPressureRepresentative EulerSobolevPointEvaluation
  EulerSobolevJointEvaluation EulerGraphPressurePotential EulerCanonicalGraphPotential

open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- Bounded evaluation of the actual finite pressure fixes a canonical common pressure representative. -/
def FiniteFamily.pointPressure (F : FiniteFamily period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) : Vector3 :=
  pointEvaluation period x (restrictOperator period (by omega : 3 ≤ 6)
    (F.signedPressurePath period 6 le_rfl t))

/-- The canonical pressure represents the actual common signed L² pressure. -/
theorem FiniteFamily.pointPressure_ae (F : FiniteFamily period hT A) (t : Icc (0 : ℝ) T) :
    (F.commonPressure period t : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      F.pointPressure period t :=
  representative_ae period (restrictOperator period (by omega : 3 ≤ 6)
    (F.signedPressurePath period 6 le_rfl t))

/-- The canonical pressure is jointly continuous in time and the cylinder point. -/
theorem FiniteFamily.pointPressure_joint_continuous (F : FiniteFamily period hT A) :
    Continuous (F.pointPressure period).uncurry :=
  path_representative_joint_continuous period
    ((restrictOperator period (by omega : 3 ≤ 6)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (F.signedPressurePath period 6 le_rfl))

/-- Proved pressure coherence supplies spatial smoothness of the canonical pressure representative. -/
theorem FiniteFamily.pointPressure_smooth (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (F.pointPressure period t) x) := by
  obtain ⟨g, hg, ha⟩ := exists_smooth_representative period (F.commonPressure period t)
    (fun n => F.pressureJet period C n t)
  have he : F.pointPressure period t = g :=
    representative_eq period _ g (smoothField_continuous period g hg) ha
  rw [he]
  exact hg x

/-- The genuine signed pressure-gradient vector field on the oscillatory physical graph. -/
def FiniteFamily.graphPressure (F : FiniteFamily period hT A) (k : ℝ)
    (t : Icc (0 : ℝ) T) (x : Vector3) : Vector3 :=
  A.κ • F.pointPressure period t (cylinderGraph period k A.direction x)

/-- The actual graph pressure-gradient field is jointly continuous. -/
theorem FiniteFamily.graphPressure_joint_continuous (F : FiniteFamily period hT A) (k : ℝ) :
    Continuous (F.graphPressure period k).uncurry :=
  ((F.pointPressure_joint_continuous period).comp
    (continuous_fst.prodMk
      ((EulerCommonPressureRepresentative.cylinderGraph_continuous period k A.direction).comp continuous_snd))).const_smul A.κ

/-- The actual common pressure has a genuine smooth scalar potential on each reciprocal-frequency graph. -/
theorem FiniteFamily.graphPressure_has_potential (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (k : ℝ) (hk : k * A.κ = 1) (t : Icc (0 : ℝ) T) :
    ∃ q : Vector3 → ℝ, ContDiff ℝ ∞ q ∧
      ∀ x, gradient q x = F.graphPressure period k t x :=
  gradientSpace_has_graph_potential period A.κ k hk A.direction
    (F.commonPressure period t) (F.commonPressure_gradient period t)
    (F.pointPressure period t) (F.pointPressure_ae period t) (F.pointPressure_smooth period C t)

/-- The actual graph pressure reconstructed by a canonical radial integral based at the origin. -/
def FiniteFamily.normalizedGraphPotential (F : FiniteFamily period hT A) (k : ℝ)
    (t : Icc (0 : ℝ) T) (x : Vector3) : ℝ :=
  radialPotential (F.graphPressure period k t) x

/-- The reconstructed scalar pressure has zero value at the origin at every time. -/
theorem FiniteFamily.normalizedGraphPotential_zero (F : FiniteFamily period hT A) (k : ℝ)
    (t : Icc (0 : ℝ) T) : F.normalizedGraphPotential period k t 0 = 0 :=
  radialPotential_zero _

/-- The normalized scalar pressure is jointly continuous, including both endpoint time slices. -/
theorem FiniteFamily.normalizedGraphPotential_joint_continuous (F : FiniteFamily period hT A) (k : ℝ) :
    Continuous (F.normalizedGraphPotential period k).uncurry :=
  radialPotential_joint_continuous _ (F.graphPressure_joint_continuous period k)

/-- The normalized scalar pressure is spatially smooth at every time. -/
theorem FiniteFamily.normalizedGraphPotential_smooth (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (k : ℝ) (hk : k * A.κ = 1) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (F.normalizedGraphPotential period k t) := by
  obtain ⟨q, hq, hg⟩ := F.graphPressure_has_potential period C k hk t
  exact radialPotential_smooth _
    (Continuous.uncurry_left t (F.graphPressure_joint_continuous period k)) q hq hg

/-- The canonical scalar pressure has the actual signed graph pressure as its gradient. -/
theorem FiniteFamily.normalizedGraphPotential_gradient (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (k : ℝ) (hk : k * A.κ = 1)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    gradient (F.normalizedGraphPotential period k t) x =
      A.κ • F.pointPressure period t (cylinderGraph period k A.direction x) := by
  obtain ⟨q, hq, hg⟩ := F.graphPressure_has_potential period C k hk t
  exact radialPotential_gradient _
    (Continuous.uncurry_left t (F.graphPressure_joint_continuous period k)) q hq hg x

end EulerCorrectionAssembly
end
end EulerChunkUnit

section EulerChunkUnit

/-! Pointwise evaluation of actual smooth coefficient multiplication in finite cylinder Sobolev spaces. -/

noncomputable section

namespace EulerSobolevPointMultiplication

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevPointEvaluation
  EulerMetricTransport

variable (period : ℝ) [Fact (0 < period)]

/-- Bounded evaluation of a genuine Sobolev coefficient product equals the literal pointwise matrix product. -/
theorem pointEvaluation_coefficient {q : ℕ} (hq : 3 ≤ q) (G : SmoothCoefficient period)
    (K : CoefficientJet period standardDirection q G) (u : SobolevSpace period q)
    (x : LiftDomain period) :
    pointEvaluation period x (restrictOperator period hq (coefficientSobolevOperator period K u)) =
      G.coefficient x (pointEvaluation period x (restrictOperator period hq u)) := by
  apply pointEvaluation_eq period x _
    (fun y => G.coefficient y (pointEvaluation period y (restrictOperator period hq u)))
  · exact (smoothField_continuous period G.coefficient G.smooth).clm_apply
      (representative_continuous period (restrictOperator period hq u))
  · simp only [value_restrictOperator, coefficientSobolevOperator_value]
    filter_upwards [G.operator_ae (value period u),
      representative_ae period (restrictOperator period hq u)] with y hG hu
    exact hG.trans (congrArg (G.coefficient y) hu)

end EulerSobolevPointMultiplication
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine pointwise time differentiation of the generically assembled correction. -/

noncomputable section

namespace EulerCorrectionAssembly

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAllOrderCorrectionData
  EulerCorrectionOperators EulerVolterraConvolution EulerSobolevPointEvaluation
  EulerSobolevJointEvaluation EulerSobolevPointMultiplication EulerSobolevCoefficientPressure
  EulerQuadraticSourceLimit EulerInviscidSobolevEvolution

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The canonical pointwise nonlinear raw source of the actual common correction. -/
def FiniteFamily.pointRawSource (F : FiniteFamily period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) : Vector3 :=
  pointEvaluation period x (restrictOperator period (by omega : 3 ≤ 6)
    (F.rawSourcePath period 6 le_rfl t))

/-- The canonical actual time derivative, defined by bounded evaluation of the genuine continuous Sobolev source. -/
def FiniteFamily.pointTimeDerivative (F : FiniteFamily period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) : Vector3 :=
  pointEvaluation period x (restrictOperator period (by omega : 3 ≤ 6)
    (((A.atOrder period 6).coefficients period le_rfl).apply t (F.solution 6 le_rfl t)))

/-- The actual pointwise time derivative is jointly continuous in time and space. -/
theorem FiniteFamily.pointTimeDerivative_joint_continuous (F : FiniteFamily period hT A) :
    Continuous (F.pointTimeDerivative period).uncurry :=
  path_representative_joint_continuous period
    ((restrictOperator period (by omega : 3 ≤ 6)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (sourcePath ((A.atOrder period 6).coefficients period le_rfl) (F.solution 6 le_rfl)))

/-- The pointwise time derivative is the literal raw-source and signed-pressure expression. -/
theorem FiniteFamily.pointTimeDerivative_eq_pressure (F : FiniteFamily period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    F.pointTimeDerivative period t x = -F.pointRawSource period t x -
      (A.metric.coefficient t).coefficient x (F.pointPressure period t x) := by
  unfold FiniteFamily.pointTimeDerivative
  rw [EulerInviscidSobolevEvolution.CorrectionData.source_sobolev]
  simp only [map_sub, map_neg]
  rw [pointEvaluation_coefficient period (by omega : 3 ≤ 6) ((A.atOrder period 6).metric.coefficient t)
    ((A.atOrder period 6).metric.jet t)]
  rfl

/-- The canonical common field has its genuine pointwise first time derivative at every interior time. -/
theorem FiniteFamily.pointField_hasDerivAt (F : FiniteFamily period hT A)
    (x : LiftDomain period) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => F.pointField period (projIcc 0 T hT.le r) x)
      (F.pointTimeDerivative period ⟨t, ht.1.le, ht.2.le⟩ x) t := by
  have hd := sobolev_hasDerivAt period T hT.le
    ((A.atOrder period 6).coefficients period le_rfl) (F.solution 6 le_rfl)
    (F.equation 6 le_rfl) t ht
  have he := (((pointEvaluation period x).comp (restrictOperator period (by omega : 3 ≤ 6))).hasFDerivAt).comp_hasDerivAt t hd
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, restrictOperator_truncate,
    FiniteFamily.pointField, FiniteFamily.pointTimeDerivative, extendPath] using he

/-- The actual pointwise correction equation uses the reconstructed signed pressure and literal matrix multiplication. -/
theorem FiniteFamily.pointField_hasDerivAt_pressure (F : FiniteFamily period hT A)
    (x : LiftDomain period) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => F.pointField period (projIcc 0 T hT.le r) x)
      (-F.pointRawSource period ⟨t, ht.1.le, ht.2.le⟩ x -
        (A.metric.coefficient ⟨t, ht.1.le, ht.2.le⟩).coefficient x
          (F.pointPressure period ⟨t, ht.1.le, ht.2.le⟩ x)) t := by
  simpa only [F.pointTimeDerivative_eq_pressure period] using F.pointField_hasDerivAt period x t ht

end EulerCorrectionAssembly
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual joint spatial and angular reflection on cylinder L² fields. -/

noncomputable section

namespace EulerCylinderReflection

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity
open scoped Topology ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- Joint negation of the spatial and periodic coordinates preserves cylinder measure. -/
theorem measurePreserving_reflection :
    MeasurePreserving (fun x : LiftDomain period => -x) (liftMeasure period) (liftMeasure period) := by
  exact (Measure.measurePreserving_neg (volume : Measure Vector3)).prod
    (Measure.measurePreserving_neg (volume : Measure (AddCircle period)))

/-- Pullback by joint spatial and angular reflection, as an actual L² isometry. -/
def reflection : LiftL2 period →ₗᵢ[ℝ] LiftL2 period :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : LiftDomain period => -x) (measurePreserving_reflection period)

/-- The L² reflection is represented by literal composition with negation. -/
theorem reflection_ae (f : LiftL2 period) :
    reflection period f =ᵐ[liftMeasure period] fun x => f (-x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_reflection period)

/-- Reflecting twice is the identity on the actual L² field. -/
@[simp] theorem reflection_involutive (f : LiftL2 period) :
    reflection period (reflection period f) = f := by
  apply Lp.ext
  filter_upwards [reflection_ae period (reflection period f),
    (measurePreserving_reflection period).quasiMeasurePreserving.ae (reflection_ae period f)] with x hx hy
  rw [hx, hy, neg_neg]

/-- Reflection preserves the actual L² norm. -/
theorem reflection_norm (f : LiftL2 period) : ‖reflection period f‖ = ‖f‖ :=
  (reflection period).norm_map f

/-- Reflection reverses translations in every spatial or angular direction. -/
theorem reflection_translation (a : LiftDomain period) (f : LiftL2 period) :
    reflection period (translation period a f) = translation period (-a) (reflection period f) := by
  apply Lp.ext
  filter_upwards [reflection_ae period (translation period a f),
    (measurePreserving_reflection period).quasiMeasurePreserving.ae (translation_ae period a f),
    translation_ae period (-a) (reflection period f),
    (measurePreserving_translation period (-a)).quasiMeasurePreserving.ae (reflection_ae period f)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  congr 1
  abel

omit [Fact (0 < period)] in
/-- Negating a translation parameter negates its point on the cylinder. -/
@[simp] theorem translationPath_neg (a : LiftTangent) (t : ℝ) :
    translationPath period a (-t) = -translationPath period a t := by
  simp [translationPath, coveringMap, neg_smul]

/-- Strong translation derivatives reverse sign under actual reflection. -/
theorem reflection_hasDerivAt (a : LiftTangent) {f g : LiftL2 period}
    (h : HasDerivAt (fun t => translation period (translationPath period a t) f) g 0) :
    HasDerivAt (fun t => translation period (translationPath period a t) (reflection period f))
      (-reflection period g) 0 := by
  have h0 : HasDerivAt (fun t => translation period (translationPath period a t) f) g ((-id) (0 : ℝ)) := by
    simpa using h
  have hn := h0.scomp 0 ((hasDerivAt_id (0 : ℝ)).neg)
  have hr := (reflection period).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hn
  convert! hr using 1
  · funext t
    change translation period (translationPath period a t) (reflection period f) =
      reflection period (translation period (translationPath period a (-t)) f)
    rw [reflection_translation, translationPath_neg, neg_neg]
  · simp

/-- A scalar test pulled back by joint negation. -/
def reflectedTest (φ : LiftDomain period → ℝ) : LiftDomain period → ℝ := fun x => φ (-x)

omit [Fact (0 < period)] in
/-- In covering coordinates reflection is exactly negation of the increment. -/
theorem localLift_reflected (φ : LiftDomain period → ℝ) (x : LiftDomain period) :
    localLift period (reflectedTest period φ) x = fun h => localLift period φ (-x) (-h) := by
  funext h
  simp [localLift, reflectedTest, neg_add_rev, add_comm]

omit [Fact (0 < period)] in
/-- Reflection preserves the class of smooth compact scalar tests. -/
theorem smoothCompactTest_reflected (φ : LiftDomain period → ℝ)
    (hφ : HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift period φ x)) :
    HasCompactSupport (reflectedTest period φ) ∧
      ∀ x, ContDiff ℝ ∞ (localLift period (reflectedTest period φ) x) := by
  refine ⟨hφ.1.comp_homeomorph (Homeomorph.neg _), fun x => ?_⟩
  rw [localLift_reflected]
  exact (hφ.2 (-x)).comp contDiff_id.neg

omit [Fact (0 < period)] in
/-- The actual lifted gradient reverses parity under joint reflection. -/
theorem liftedGradient_reflected (κ : ℝ) (m : Vector3) (φ : LiftDomain period → ℝ)
    (hφ : ∀ x, ContDiff ℝ ∞ (localLift period φ x)) (x : LiftDomain period) :
    liftedGradient period κ m (reflectedTest period φ) x = -liftedGradient period κ m φ (-x) := by
  have hd := ((hφ (-x)).differentiable (by simp) (0 : LiftTangent)).hasFDerivAt
  have hn := (hasFDerivAt_id (𝕜 := ℝ) (0 : LiftTangent)).neg
  have hd0 : HasFDerivAt (localLift period φ (-x)) (fderiv ℝ (localLift period φ (-x)) 0)
      ((-id) (0 : LiftTangent)) := by simpa using hd
  have hh := hd0.comp (0 : LiftTangent) hn
  have hder : fderiv ℝ (localLift period (reflectedTest period φ) x) 0 =
      -fderiv ℝ (localLift period φ (-x)) 0 := by
    rw [localLift_reflected]
    simpa [Function.comp_def] using hh.fderiv
  ext i
  simp [liftedGradient, hder, add_comm]

end EulerCylinderReflection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Reflection invariance of the concrete lifted-gradient space and pressure solve. -/

noncomputable section

namespace EulerGradientReflection

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerLiftedPressure EulerCylinderReflection EulerSpatialSobolevInverse
open scoped ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Reflecting a genuine smooth test gradient gives the negative gradient
of the reflected scalar test. -/
theorem reflection_testGradient (κ : ℝ) (m : Vector3) (φ : LiftDomain period → ℝ)
    (hφ : HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift period φ x)) :
    reflection period (testGradientLp period κ m φ hφ) =
      -testGradientLp period κ m (reflectedTest period φ) (smoothCompactTest_reflected period φ hφ) := by
  apply Lp.ext
  filter_upwards [reflection_ae period (testGradientLp period κ m φ hφ),
    (measurePreserving_reflection period).quasiMeasurePreserving.ae (testGradientLp_ae period κ m φ hφ),
    Lp.coeFn_neg (testGradientLp period κ m (reflectedTest period φ) (smoothCompactTest_reflected period φ hφ)),
    testGradientLp_ae period κ m (reflectedTest period φ) (smoothCompactTest_reflected period φ hφ)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3]
  change liftedGradient period κ m φ (-x) =
    -(testGradientLp period κ m (reflectedTest period φ) (smoothCompactTest_reflected period φ hφ) x)
  rw [h4, liftedGradient_reflected period κ m φ hφ.2 x, neg_neg]

/-- Reflection preserves the closure of the span of actual test gradients. -/
theorem gradientSpace_reflection_mem (κ : ℝ) (m : Vector3) {g : LiftL2 period}
    (hg : g ∈ gradientSpace period κ m) : reflection period g ∈ gradientSpace period κ m := by
  let R := (reflection period).toContinuousLinearMap
  have hspan : Submodule.span ℝ
      {f : LiftL2 period | ∃ φ : LiftDomain period → ℝ,
        (HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift period φ x)) ∧
        f =ᵐ[liftMeasure period] liftedGradient period κ m φ} ≤
      (gradientSpace period κ m).comap R.toLinearMap := by
    apply Submodule.span_le.2
    rintro f ⟨φ, hφ, hf⟩
    have heq : f = testGradientLp period κ m φ hφ := Lp.ext (hf.trans (testGradientLp_ae period κ m φ hφ).symm)
    change reflection period f ∈ gradientSpace period κ m
    rw [heq, reflection_testGradient]
    exact (gradientSpace period κ m).neg_mem (testGradient_mem period κ m
      (testGradientLp_mem_generators period κ m (reflectedTest period φ) (smoothCompactTest_reflected period φ hφ)))
  have hclosed : IsClosed ((gradientSpace period κ m).comap R.toLinearMap : Set (LiftL2 period)) :=
    (gradientSpace_closed period κ m).preimage R.continuous
  exact (Submodule.topologicalClosure_minimal _ hspan hclosed) hg

/-- Reflection maps the concrete lifted-gradient subspace onto itself. -/
theorem gradientSpace_map_reflection (κ : ℝ) (m : Vector3) :
    (gradientSpace period κ m).map (reflection period).toLinearMap = gradientSpace period κ m := by
  apply le_antisymm
  · rintro g ⟨f, hf, rfl⟩
    exact gradientSpace_reflection_mem period κ m hf
  · intro g hg
    exact ⟨reflection period g, gradientSpace_reflection_mem period κ m hg, reflection_involutive period g⟩

/-- The genuine orthogonal gradient projection commutes with joint reflection. -/
theorem gradientProjection_reflection (κ : ℝ) (m : Vector3) (f : LiftL2 period) :
    reflection period (gradientProjection period κ m f) = gradientProjection period κ m (reflection period f) := by
  have hmap := gradientSpace_map_reflection period κ m
  let : ((gradientSpace period κ m).map (reflection period).toLinearMap).HasOrthogonalProjection := by
    rw [hmap]
    infer_instance
  simpa only [gradientProjection, hmap] using
    (reflection period).map_starProjection (gradientSpace period κ m) f

/-- The actual weak divergence-free constraint is preserved by reflection. -/
theorem divergenceFreeSpace_reflection_mem (κ : ℝ) (m : Vector3) {f : LiftL2 period}
    (hf : f ∈ divergenceFreeSpace period κ m) : reflection period f ∈ divergenceFreeSpace period κ m := by
  have hz : gradientProjection period κ m f = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (gradientSpace period κ m)).mpr hf
  apply (Submodule.starProjection_apply_eq_zero_iff (gradientSpace period κ m)).mp
  change gradientProjection period κ m (reflection period f) = 0
  rw [← gradientProjection_reflection, hz, map_zero]

/-- An even coefficient field commutes with the actual reflection isometry. -/
theorem coefficientOperator_reflection (A : SmoothCoefficient period)
    (hA : ∀ x, A.coefficient (-x) = A.coefficient x) (f : LiftL2 period) :
    reflection period (A.operator f) = A.operator (reflection period f) := by
  apply Lp.ext
  filter_upwards [reflection_ae period (A.operator f),
    (measurePreserving_reflection period).quasiMeasurePreserving.ae (A.operator_ae f),
    A.operator_ae (reflection period f), reflection_ae period f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, hA]

/-- Uniqueness of the concrete coercive pressure inverse proves its
reflection covariance for the actual even metric. -/
theorem pressure_reflection (A : SmoothCoefficient period)
    (hA : ∀ x, A.coefficient (-x) = A.coefficient x)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v,v⟫_ℝ) (f : LiftL2 period) :
    reflection period (A.pressure κ m c hc hpos f) =
      A.pressure κ m c hc hpos (reflection period f) := by
  apply liftedPressure_unique period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hpos
  · exact gradientSpace_reflection_mem period κ m
      (liftedPressure_mem period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hpos f)
  · change gradientProjection period κ m (A.operator (reflection period (A.pressure κ m c hc hpos f))) = _
    rw [← coefficientOperator_reflection period A hA, ← gradientProjection_reflection]
    have he := liftedPressure_equation period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hpos f
    change gradientProjection period κ m (A.operator (A.pressure κ m c hc hpos f)) =
      gradientProjection period κ m f at he
    rw [he, gradientProjection_reflection]

end EulerGradientReflection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Joint reflection on the actual complete cylinder Sobolev spaces. -/

noncomputable section

namespace EulerSobolevReflection

open EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolevSpace
  EulerCylinderReflection EulerGradientReflection EulerCylinderSobolev
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Reflection of a derivative array includes the sign of each derivative word. -/
def reflectionArrayOperator (q : ℕ) :
    SobolevSpace period q →L[ℝ] (SobolevWord q → LiftL2 period) :=
  ContinuousLinearMap.pi fun w => ((-1 : ℝ) ^ w.1.val) •
    ((reflection period).toContinuousLinearMap.comp (wordOperator period w))

/-- The signed derivative array satisfies the actual strong-derivative compatibility. -/
theorem reflectionArray_mem (q : ℕ) (u : SobolevSpace period q) :
    reflectionArrayOperator period q u ∈ (sobolevSubspace period q).toSubmodule := by
  apply ClosedSubmodule.mem_iInf.mpr
  intro e
  have hd := word_hasDerivAt period u e.1.isLt e.2.1 e.2.2
  have hr := (reflection_hasDerivAt period (standardDirection e.2.2) hd).const_smul ((-1 : ℝ) ^ e.1.val)
  change HasDerivAt (fun t => translation period (translationPath period (standardDirection e.2.2) t)
    (((-1 : ℝ) ^ e.1.val) • reflection period (u.val (edgeParent e))))
    (((-1 : ℝ) ^ (e.1.val + 1)) • reflection period (u.val (edgeChild e))) 0
  convert! hr using 1
  · funext t
    rw [map_smul]
    rfl
  · simp only [pow_succ, mul_smul, neg_one_smul, smul_neg]
    rfl

/-- Joint pullback reflection as a genuine bounded map of the complete Sobolev space. -/
def sobolevReflection (q : ℕ) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  (reflectionArrayOperator period q).codRestrict (sobolevSubspace period q).toSubmodule
    (reflectionArray_mem period q)

/-- The derivative coordinates of reflection have exactly the alternating signs. -/
@[simp] theorem sobolevReflection_apply {q : ℕ} (u : SobolevSpace period q) (w : SobolevWord q) :
    (sobolevReflection period q u).val w = (-1 : ℝ) ^ w.1.val • reflection period (u.val w) := rfl

/-- The underlying field is the actual L² pullback by joint negation. -/
@[simp] theorem value_sobolevReflection {q : ℕ} (u : SobolevSpace period q) :
    value period (sobolevReflection period q u) = reflection period (value period u) := by
  change (-1 : ℝ) ^ 0 • reflection period (value period u) = _
  simp

/-- Joint reflection is involutive on the complete Sobolev space. -/
@[simp] theorem sobolevReflection_involutive {q : ℕ} (u : SobolevSpace period q) :
    sobolevReflection period q (sobolevReflection period q u) = u := by
  apply value_injective period
  rw [value_sobolevReflection, value_sobolevReflection, reflection_involutive]

/-- Every genuine derivative coordinate keeps its L² norm under reflection. -/
theorem sobolevReflection_word_norm {q : ℕ} (u : SobolevSpace period q) (w : SobolevWord q) :
    ‖(sobolevReflection period q u).val w‖ = ‖u.val w‖ := by
  rw [sobolevReflection_apply, norm_smul, reflection_norm, norm_pow]
  norm_num

/-- Reflection preserves the actual finite Sobolev norm. -/
theorem sobolevReflection_norm {q : ℕ} (u : SobolevSpace period q) :
    ‖sobolevReflection period q u‖ = ‖u‖ := by
  apply le_antisymm
  · change ‖(sobolevReflection period q u).val‖ ≤ ‖u.val‖
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg u.val)).mpr
    intro w
    rw [sobolevReflection_word_norm]
    exact norm_le_pi_norm u.val w
  · change ‖u.val‖ ≤ ‖(sobolevReflection period q u).val‖
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro w
    have hh := norm_le_pi_norm (sobolevReflection period q u).val w
    rwa [sobolevReflection_word_norm] at hh

/-- Reflection also preserves the source's sum-over-derivatives Sobolev norm. -/
theorem sobolevReflection_sumNorm {q : ℕ} (u : SobolevSpace period q) :
    sumNorm period (sobolevReflection period q u) = sumNorm period u := by
  unfold sumNorm
  exact Finset.sum_congr rfl fun w _ => sobolevReflection_word_norm period u w

/-- Truncating the Sobolev order commutes with actual reflection. -/
theorem truncate_reflection {q : ℕ} (u : SobolevSpace period (q + 1)) :
    truncateOperator period q (sobolevReflection period (q + 1) u) =
      sobolevReflection period q (truncateOperator period q u) := by
  apply value_injective period
  simp only [value_truncateOperator, value_sobolevReflection]

/-- Every actual coordinate derivative reverses sign under joint reflection. -/
theorem derivative_reflection {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q + 1)) :
    derivativeOperator period q i (sobolevReflection period (q + 1) u) =
      -sobolevReflection period q (derivativeOperator period q i u) := by
  apply Subtype.ext
  funext w
  change (-1 : ℝ) ^ (w.1.val + 1) • reflection period (u.val (derivativeIndex i w)) =
    -((-1 : ℝ) ^ w.1.val • reflection period (u.val (derivativeIndex i w)))
  simp only [pow_succ, mul_smul, neg_one_smul, smul_neg]

/-- The symmetry whose fixed points are odd velocity fields. -/
def oddReflection (q : ℕ) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  -sobolevReflection period q

/-- Odd reflection is represented by minus the field at the reflected point. -/
@[simp] theorem oddReflection_apply {q : ℕ} (u : SobolevSpace period q) :
    oddReflection period q u = -sobolevReflection period q u := rfl

/-- The signed reflection is involutive. -/
theorem oddReflection_involutive {q : ℕ} (u : SobolevSpace period q) :
    oddReflection period q (oddReflection period q u) = u := by
  simp only [oddReflection_apply, map_neg, neg_neg, sobolevReflection_involutive]

/-- The signed reflection preserves the Sobolev norm. -/
theorem oddReflection_norm {q : ℕ} (u : SobolevSpace period q) :
    ‖oddReflection period q u‖ = ‖u‖ := by rw [oddReflection_apply, norm_neg, sobolevReflection_norm]

/-- Signed reflection preserves the genuine weak divergence constraint. -/
theorem oddReflection_divergenceFree {q : ℕ} (κ : ℝ) (m : Vector3) (u : SobolevSpace period q)
    (hu : value period u ∈ divergenceFreeSpace period κ m) :
    value period (oddReflection period q u) ∈ divergenceFreeSpace period κ m := by
  change -value period (sobolevReflection period q u) ∈ divergenceFreeSpace period κ m
  rw [value_sobolevReflection]
  exact (divergenceFreeSpace period κ m).neg_mem (divergenceFreeSpace_reflection_mem period κ m hu)

end EulerSobolevReflection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Reflection covariance of the literal Sobolev product, transport and pressure operators. -/

noncomputable section

namespace EulerSobolevParityOperators

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace
  EulerSobolevCoefficientPressure EulerSobolevL2Product EulerSobolevTransport EulerCorrectionOperators
  EulerCylinderReflection EulerGradientReflection EulerSobolevReflection

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited Sobolev additive normed-group instance. -/
local instance paritySobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The inherited real Sobolev module instance. -/
local instance paritySobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance
/-- The inherited normed-group instance on the actual bilinear operator space. -/
local instance parityBilinearGroup (q : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q) := inferInstance

/-- Reflection of the actual Sobolev product is the product of reflected fields. -/
theorem product_reflection {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u v : SobolevSpace period q) :
    sobolevReflection period q (productHq period hq L hL u v) =
      productHq period hq L hL (sobolevReflection period q u) (sobolevReflection period q v) := by
  apply value_injective period
  rw [value_sobolevReflection]
  apply Lp.ext
  have hp := productHq_ae period hq L hL (sobolevReflection period q u) (sobolevReflection period q v)
  simp only [value_sobolevReflection] at hp
  filter_upwards [reflection_ae period (value period (productHq period hq L hL u v)),
    (measurePreserving_reflection period).quasiMeasurePreserving.ae (productHq_ae period hq L hL u v),
    hp, reflection_ae period (value period u), reflection_ae period (value period v)]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

/-- The actual bilinear Sobolev product changes sign in its second input. -/
theorem product_neg_right {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u v : SobolevSpace period q) :
    productHq period hq L hL u (-v) = -productHq period hq L hL u v :=
  map_neg (productHqBilinear period hq L hL u) v

/-- The literal transport operator reverses under joint pullback reflection. -/
theorem transport_reflection {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (q+1)) :
    transportBilinear period hq L hL (sobolevReflection period (q+1) u) (sobolevReflection period (q+1) v) =
      -sobolevReflection period q (transportBilinear period hq L hL u v) := by
  have hi (i : Fin 4) :
      productHq period hq (L i) (hL i) (truncateOperator period q (sobolevReflection period (q+1) u))
        (derivativeOperator period q i (sobolevReflection period (q+1) v)) =
      -sobolevReflection period q (productHq period hq (L i) (hL i)
        (truncateOperator period q u) (derivativeOperator period q i v)) := by
    rw [truncate_reflection period u, derivative_reflection period i v,
      product_neg_right period hq (L i) (hL i)]
    exact congrArg Neg.neg (product_reflection period hq (L i) (hL i)
      (truncateOperator period q u) (derivativeOperator period q i v)).symm
  have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 4))) rfl (fun i _ => hi i)
  simpa only [transportBilinear_apply, map_sum, Finset.sum_neg_distrib] using hh

/-- Actual even coefficient multiplication commutes with Sobolev reflection. -/
theorem coefficient_reflection {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A)
    (hA : ∀ x, A.coefficient (-x) = A.coefficient x) (u : SobolevSpace period q) :
    sobolevReflection period q (coefficientSobolevOperator period K u) =
      coefficientSobolevOperator period K (sobolevReflection period q u) := by
  apply value_injective period
  rw [value_sobolevReflection, coefficientSobolevOperator_value, coefficientSobolevOperator_value,
    value_sobolevReflection, coefficientOperator_reflection period A hA]

/-- Actual odd coefficient multiplication anticommutes with the L² reflection. -/
theorem odd_coefficient_L2_reflection (A : SmoothCoefficient period)
    (hA : ∀ x, A.coefficient (-x) = -A.coefficient x) (f : LiftL2 period) :
    reflection period (A.operator f) = -A.operator (reflection period f) := by
  apply Lp.ext
  filter_upwards [reflection_ae period (A.operator f),
    (measurePreserving_reflection period).quasiMeasurePreserving.ae (A.operator_ae f),
    Lp.coeFn_neg (A.operator (reflection period f)), A.operator_ae (reflection period f),
    reflection_ae period f] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  change A.coefficient (-x) (f (-x)) = -(A.operator (reflection period f) x)
  rw [h4, h5, hA, neg_apply]

/-- Actual odd coefficient multiplication anticommutes with Sobolev reflection. -/
theorem odd_coefficient_reflection {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A)
    (hA : ∀ x, A.coefficient (-x) = -A.coefficient x) (u : SobolevSpace period q) :
    sobolevReflection period q (coefficientSobolevOperator period K u) =
      -coefficientSobolevOperator period K (sobolevReflection period q u) := by
  apply value_injective period
  change value period (sobolevReflection period q (coefficientSobolevOperator period K u)) =
    -value period (coefficientSobolevOperator period K (sobolevReflection period q u))
  rw [value_sobolevReflection, coefficientSobolevOperator_value, coefficientSobolevOperator_value,
    value_sobolevReflection, odd_coefficient_L2_reflection period A hA]

/-- The concrete coercive pressure acts covariantly at every Sobolev order. -/
theorem pressureSobolev_reflection {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A)
    (hA : ∀ x, A.coefficient (-x) = A.coefficient x)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v,v⟫_ℝ) (u : SobolevSpace period q) :
    sobolevReflection period q (pressureSobolevOperator period K κ m c hc hpos u) =
      pressureSobolevOperator period K κ m c hc hpos (sobolevReflection period q u) := by
  apply value_injective period
  rw [value_sobolevReflection, pressureSobolevOperator_value, pressureSobolevOperator_value,
    value_sobolevReflection, pressure_reflection period A hA]

/-- The actual pressure-corrected forcing commutes with reflection for an even metric. -/
theorem projectedSource_reflection {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A)
    (hA : ∀ x, A.coefficient (-x) = A.coefficient x)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v,v⟫_ℝ) (u : SobolevSpace period q) :
    sobolevReflection period q (projectedSourceOperator period K κ m c hc hpos u) =
      projectedSourceOperator period K κ m c hc hpos (sobolevReflection period q u) := by
  change sobolevReflection period q (u - coefficientSobolevOperator period K
    (pressureSobolevOperator period K κ m c hc hpos u)) =
    sobolevReflection period q u - coefficientSobolevOperator period K
      (pressureSobolevOperator period K κ m c hc hpos (sobolevReflection period q u))
  rw [map_sub, coefficient_reflection period K hA, pressureSobolev_reflection period K hA]

/-- The coordinate product reflects without a derivative sign. -/
theorem coordinateProduct_reflection {q : ℕ} (hq : 6 ≤ q) (i : Fin 3)
    (u v : SobolevSpace period (q+1)) :
    coordinateProduct period hq i (sobolevReflection period (q+1) u) (sobolevReflection period (q+1) v) =
      sobolevReflection period q (coordinateProduct period hq i u v) := by
  change productHq period hq (EulerVectorCylinder.coordinate 3 i) (EulerVectorCylinder.coordinate_norm_le 3 i)
    (truncateOperator period q (sobolevReflection period (q+1) u))
    (truncateOperator period q (sobolevReflection period (q+1) v)) =
    sobolevReflection period q (productHq period hq (EulerVectorCylinder.coordinate 3 i)
      (EulerVectorCylinder.coordinate_norm_le 3 i) (truncateOperator period q u) (truncateOperator period q v))
  exact (congrArg₂ (productHq period hq (EulerVectorCylinder.coordinate 3 i) (EulerVectorCylinder.coordinate_norm_le 3 i))
    (truncate_reflection period u) (truncate_reflection period v)).trans
    (product_reflection period hq (EulerVectorCylinder.coordinate 3 i)
      (EulerVectorCylinder.coordinate_norm_le 3 i) (truncateOperator period q u) (truncateOperator period q v)).symm

/-- The actual algebraic Euler term reverses reflection because its
coefficient fields, `κ F⁻¹ ∂ᵢF`, are odd. -/
theorem algebraic_reflection {q : ℕ} (hq : 6 ≤ q)
    (A : Fin 3 → SmoothCoefficient period) (K : ∀ i, CoefficientJet period standardDirection q (A i))
    (hA : ∀ i x, (A i).coefficient (-x) = -(A i).coefficient x)
    (u v : SobolevSpace period (q+1)) :
    algebraicBilinear period hq (fun i => coefficientSobolevOperator period (K i))
      (sobolevReflection period (q+1) u) (sobolevReflection period (q+1) v) =
      -sobolevReflection period q (algebraicBilinear period hq (fun i => coefficientSobolevOperator period (K i)) u v) := by
  have hi (i : Fin 3) : coefficientSobolevOperator period (K i)
      (coordinateProduct period hq i (sobolevReflection period (q+1) u) (sobolevReflection period (q+1) v)) =
      -sobolevReflection period q (coefficientSobolevOperator period (K i) (coordinateProduct period hq i u v)) := by
    have hp := congrArg (coefficientSobolevOperator period (K i)) (coordinateProduct_reflection period hq i u v)
    have hc := congrArg Neg.neg (odd_coefficient_reflection period (K i) (hA i) (coordinateProduct period hq i u v))
    simp only [neg_neg] at hc
    exact hp.trans hc.symm
  have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3))) rfl (fun i _ => hi i)
  simpa only [algebraicBilinear_apply, map_sum, Finset.sum_neg_distrib] using hh

/-- The literal Euler bilinear term reverses pullback reflection. -/
theorem eulerBilinear_reflection {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (A : Fin 3 → SmoothCoefficient period) (K : ∀ i, CoefficientJet period standardDirection q (A i))
    (hA : ∀ i x, (A i).coefficient (-x) = -(A i).coefficient x)
    (u v : SobolevSpace period (q+1)) :
    eulerBilinear period hq L hL (fun i => coefficientSobolevOperator period (K i))
      (sobolevReflection period (q+1) u) (sobolevReflection period (q+1) v) =
      -sobolevReflection period q (eulerBilinear period hq L hL (fun i => coefficientSobolevOperator period (K i)) u v) := by
  change transportBilinear period hq L hL _ _ + algebraicBilinear period hq _ _ _ =
    -sobolevReflection period q (transportBilinear period hq L hL u v + algebraicBilinear period hq _ u v)
  have hh := congrArg₂ HAdd.hAdd (transport_reflection period hq L hL u v) (algebraic_reflection period hq A K hA u v)
  exact hh.trans ((neg_add _ _).symm.trans
    (congrArg Neg.neg (map_add (sobolevReflection period q)
      (transportBilinear period hq L hL u v)
      (algebraicBilinear period hq (fun i => coefficientSobolevOperator period (K i)) u v))).symm)

/-- Signed reflection is an exact symmetry of the actual bilinear Euler term. -/
theorem eulerBilinear_oddReflection {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (A : Fin 3 → SmoothCoefficient period) (K : ∀ i, CoefficientJet period standardDirection q (A i))
    (hA : ∀ i x, (A i).coefficient (-x) = -(A i).coefficient x)
    (u v : SobolevSpace period (q+1)) :
    oddReflection period q (eulerBilinear period hq L hL (fun i => coefficientSobolevOperator period (K i)) u v) =
      eulerBilinear period hq L hL (fun i => coefficientSobolevOperator period (K i))
        (oddReflection period (q+1) u) (oddReflection period (q+1) v) := by
  simp only [oddReflection_apply, map_neg, neg_apply, neg_neg]
  exact (eulerBilinear_reflection period hq L hL A K hA u v).symm

end EulerSobolevParityOperators
end
end EulerChunkUnit

section EulerChunkUnit

/-! Joint odd symmetry of the actual correction source and its coercive pressure. -/

noncomputable section

namespace EulerCorrectionParity

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace
  EulerSobolevCoefficientPressure EulerSobolevTransport EulerCorrectionOperators
  EulerCylinderReflection EulerGradientReflection EulerSobolevReflection EulerSobolevParityOperators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Exact equivariance of the residual plus the linearized quadratic increment. -/
theorem linearized_source_equivariant (R : X →L[ℝ] X) (S : Y →L[ℝ] Y)
    (B : X →L[ℝ] X →L[ℝ] Y) (C : X →L[ℝ] Y) (z : X) (r : Y)
    (hB : ∀ u v, S (B u v) = B (R u) (R v)) (hC : ∀ u, S (C u) = C (R u))
    (hz : R z = z) (hr : S r = r) (e : X) :
    S (r + linearize B C z e + B e e) = r + linearize B C z (R e) + B (R e) (R e) := by
  simp only [linearize_apply, map_add, hB, hC, hz, hr]

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited Sobolev additive normed-group instance. -/
local instance correctionParityGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The inherited real Sobolev module instance. -/
local instance correctionParitySpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Signed reflection on Sobolev fields has the literal signed L² value. -/
theorem value_oddReflection {q : ℕ} (u : SobolevSpace period q) :
    value period (oddReflection period q u) = -reflection period (value period u) := by
  change -value period (sobolevReflection period q u) = _
  rw [value_sobolevReflection]

/-- Actual almost-everywhere odd parity is precisely a fixed point of signed reflection. -/
theorem oddReflection_fixed_of_ae {q : ℕ} (u : SobolevSpace period q)
    (hu : ∀ᵐ x ∂liftMeasure period, value period u (-x) = -value period u x) :
    oddReflection period q u = u := by
  apply value_injective period
  rw [value_oddReflection]
  have hh : reflection period (value period u) = -value period u := by
    apply Lp.ext
    filter_upwards [reflection_ae period (value period u), Lp.coeFn_neg (value period u), hu]
      with x h1 h2 h3
    rw [h1, h2]
    exact h3
  rw [hh, neg_neg]

/-- Signed reflection commutes with restriction to the next Sobolev order. -/
theorem truncate_oddReflection {q : ℕ} (u : SobolevSpace period (q+1)) :
    truncateOperator period q (oddReflection period (q+1) u) =
      oddReflection period q (truncateOperator period q u) := by
  simp only [oddReflection_apply, map_neg]
  exact congrArg Neg.neg (truncate_reflection period u)

/-- An actual even coefficient commutes with signed reflection. -/
theorem coefficient_oddReflection {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A)
    (hA : ∀ x, A.coefficient (-x) = A.coefficient x) (u : SobolevSpace period q) :
    oddReflection period q (coefficientSobolevOperator period K u) =
      coefficientSobolevOperator period K (oddReflection period q u) := by
  simp only [oddReflection_apply, map_neg]
  exact congrArg Neg.neg (coefficient_reflection period K hA u)

/-- The actual pressure inverse commutes with signed reflection for an even metric. -/
theorem pressure_oddReflection {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A)
    (hA : ∀ x, A.coefficient (-x) = A.coefficient x)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v,v⟫_ℝ) (u : SobolevSpace period q) :
    oddReflection period q (pressureSobolevOperator period K κ m c hc hpos u) =
      pressureSobolevOperator period K κ m c hc hpos (oddReflection period q u) := by
  simp only [oddReflection_apply, map_neg]
  exact congrArg Neg.neg (pressureSobolev_reflection period K hA κ m c hc hpos u)

/-- The actual pressure-corrected source commutes with signed reflection. -/
theorem projectedSource_oddReflection {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A)
    (hA : ∀ x, A.coefficient (-x) = A.coefficient x)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v,v⟫_ℝ) (u : SobolevSpace period q) :
    oddReflection period q (projectedSourceOperator period K κ m c hc hpos u) =
      projectedSourceOperator period K κ m c hc hpos (oddReflection period q u) := by
  simp only [oddReflection_apply, map_neg]
  exact congrArg Neg.neg (projectedSource_reflection period K hA κ m c hc hpos u)

/-- The literal non-pressure correction source has odd-reflection symmetry
under the source's actual even linear and odd quadratic coefficients. -/
theorem rawSource_oddReflection {q : ℕ} (hq : 6 ≤ q) {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (t : T)
    (hL : ∀ x, (D.linear.coefficient t).coefficient (-x) = (D.linear.coefficient t).coefficient x)
    (hQ : ∀ i x, ((D.quadratic i).coefficient t).coefficient (-x) = -((D.quadratic i).coefficient t).coefficient x)
    (hz : oddReflection period (q+1) (D.approximation t) = D.approximation t)
    (hr : oddReflection period q (D.residual t) = D.residual t)
    (e : SobolevSpace period (q+1)) :
    oddReflection period q (D.rawSource period hq t e) =
      D.rawSource period hq t (oddReflection period (q+1) e) := by
  let L := velocityComponents D.κ D.direction
  let hLnorm := velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound
  let F := eulerBilinear period hq L hLnorm (fun i => coefficientSobolevOperator period ((D.quadratic i).jet t))
  let C := (coefficientSobolevOperator period (D.linear.jet t)).comp (truncateOperator period q)
  have hF (u v : SobolevSpace period (q+1)) : oddReflection period q (F u v) =
      F (oddReflection period (q+1) u) (oddReflection period (q+1) v) :=
    eulerBilinear_oddReflection period hq L hLnorm (fun i => (D.quadratic i).coefficient t)
      (fun i => (D.quadratic i).jet t) hQ u v
  have hC (u : SobolevSpace period (q+1)) : oddReflection period q (C u) = C (oddReflection period (q+1) u) :=
    (coefficient_oddReflection period (D.linear.jet t) hL (truncateOperator period q u)).trans
      (congrArg (coefficientSobolevOperator period (D.linear.jet t)) (truncate_oddReflection period u).symm)
  exact linearized_source_equivariant (oddReflection period (q+1)) (oddReflection period q) F C
    (D.approximation t) (D.residual t) hF hC hz hr e

/-- The genuine correction pressure transforms by signed reflection,
with its sign fixed by the actual pressure definition. -/
theorem correction_pressure_oddReflection {q : ℕ} (hq : 6 ≤ q) {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (t : T)
    (hG : ∀ x, (D.metric.coefficient t).coefficient (-x) = (D.metric.coefficient t).coefficient x)
    (hL : ∀ x, (D.linear.coefficient t).coefficient (-x) = (D.linear.coefficient t).coefficient x)
    (hQ : ∀ i x, ((D.quadratic i).coefficient t).coefficient (-x) = -((D.quadratic i).coefficient t).coefficient x)
    (hz : oddReflection period (q+1) (D.approximation t) = D.approximation t)
    (hr : oddReflection period q (D.residual t) = D.residual t)
    (e : SobolevSpace period (q+1)) :
    oddReflection period q (D.pressure period hq t e) =
      D.pressure period hq t (oddReflection period (q+1) e) := by
  change oddReflection period q (-(pressureSobolevOperator period (D.metric.jet t) D.κ D.direction
    D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e))) = _
  rw [map_neg]
  exact congrArg Neg.neg ((pressure_oddReflection period (D.metric.jet t) hG D.κ D.direction
    D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e)).trans
    (congrArg (pressureSobolevOperator period (D.metric.jet t) D.κ D.direction D.coercivity D.coercivity_pos
      (D.metric_pos t)) (rawSource_oddReflection period hq D t hL hQ hz hr e)))

/-- The literal projected nonlinear correction equation has the required
odd symmetry, derived from the concrete parity of its prescribed fields. -/
theorem correction_source_oddReflection {q : ℕ} (hq : 6 ≤ q) {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (t : T)
    (hG : ∀ x, (D.metric.coefficient t).coefficient (-x) = (D.metric.coefficient t).coefficient x)
    (hL : ∀ x, (D.linear.coefficient t).coefficient (-x) = (D.linear.coefficient t).coefficient x)
    (hQ : ∀ i x, ((D.quadratic i).coefficient t).coefficient (-x) = -((D.quadratic i).coefficient t).coefficient x)
    (hz : oddReflection period (q+1) (D.approximation t) = D.approximation t)
    (hr : oddReflection period q (D.residual t) = D.residual t)
    (e : SobolevSpace period (q+1)) :
    oddReflection period q ((D.coefficients period hq).apply t e) =
      (D.coefficients period hq).apply t (oddReflection period (q+1) e) := by
  change oddReflection period q (-(projectedSourceOperator period (D.metric.jet t) D.κ D.direction
    D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e))) = _
  rw [map_neg]
  exact congrArg Neg.neg ((projectedSource_oddReflection period (D.metric.jet t) hG D.κ D.direction
    D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e)).trans
    (congrArg (projectedSourceOperator period (D.metric.jet t) D.κ D.direction D.coercivity D.coercivity_pos
      (D.metric_pos t)) (rawSource_oddReflection period hq D t hL hQ hz hr e)))

end EulerCorrectionParity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Odd parity of actual inviscid correction solutions, proved by genuine PDE uniqueness. -/

noncomputable section

namespace EulerInviscidCorrectionParity

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerCorrectionStabilityBudget EulerInviscidCorrectionUniqueness
  EulerVolterraConvolution EulerCylinderReflection EulerSobolevReflection EulerCorrectionParity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited finite Sobolev normed-group instance. -/
local instance inviscidParityGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The inherited real finite Sobolev module instance. -/
local instance inviscidParitySpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Every actual zero-initial inviscid correction is odd under the
source's genuine parity hypotheses on the prescribed fields and coefficients.
The reflected path solves the literal same equation; uniqueness is proved
by the existing metric-energy theorem, not assumed. -/
theorem inviscid_correction_odd {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T)) (B : StabilityBudget period hT D)
    (hG : ∀ t x, (D.metric.coefficient t).coefficient (-x) = (D.metric.coefficient t).coefficient x)
    (hL : ∀ t x, (D.linear.coefficient t).coefficient (-x) = (D.linear.coefficient t).coefficient x)
    (hQ : ∀ t i x, ((D.quadratic i).coefficient t).coefficient (-x) = -((D.quadratic i).coefficient t).coefficient x)
    (hzOdd : ∀ t, oddReflection period (q+1) (D.approximation t) = D.approximation t)
    (hrOdd : ∀ t, oddReflection period q (D.residual t) = D.residual t)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hi : u ⟨0,le_rfl,hT⟩ = 0)
    (hu : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT u r))
        (value period ((D.coefficients period hq).apply ⟨t,ht.1.le,ht.2.le⟩ (u ⟨t,ht.1.le,ht.2.le⟩))) t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ t, value period (u t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∀ t, oddReflection period (q+1) (u t) = u t := by
  let v := (oddReflection period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u
  have hv0 : v ⟨0,le_rfl,hT⟩ = 0 := by
    change oddReflection period (q+1) (u ⟨0,le_rfl,hT⟩) = 0
    rw [hi, map_zero]
  have hv : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT v r))
        (value period ((D.coefficients period hq).apply ⟨t,ht.1.le,ht.2.le⟩ (v ⟨t,ht.1.le,ht.2.le⟩))) t := by
    intro t ht
    let τ : Icc (0 : ℝ) T := ⟨t,ht.1.le,ht.2.le⟩
    have hd := ((reflection period).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hu t ht)).neg
    have he := congrArg (value period (q := q))
      (correction_source_oddReflection period hq D τ (hG τ) (hL τ) (hQ τ) (hzOdd τ) (hrOdd τ) (u τ))
    rw [value_oddReflection] at he
    convert! hd using 1
    · funext r
      change value period (oddReflection period (q+1) (u (projIcc 0 T hT r))) =
        -reflection period (value period (u (projIcc 0 T hT r)))
      exact value_oddReflection period _
    · exact he.symm
  have hvd : ∀ t, value period (v t) ∈ divergenceFreeSpace period D.κ D.direction := by
    intro t
    exact oddReflection_divergenceFree period D.κ D.direction (u t) (hud t)
  have he := inviscid_correction_unique period hq T hT D B u v (hi.trans hv0.symm) hu hv hz hud hvd
  intro t
  exact (congrArg (fun f => f t) he).symm

/-- The actual signed coercive correction pressure has odd gradient parity
at every time once the correction parity has been established. -/
theorem inviscid_correction_pressure_odd {q : ℕ} (hq : 6 ≤ q) {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (t : T)
    (hG : ∀ x, (D.metric.coefficient t).coefficient (-x) = (D.metric.coefficient t).coefficient x)
    (hL : ∀ x, (D.linear.coefficient t).coefficient (-x) = (D.linear.coefficient t).coefficient x)
    (hQ : ∀ i x, ((D.quadratic i).coefficient t).coefficient (-x) = -((D.quadratic i).coefficient t).coefficient x)
    (hz : oddReflection period (q+1) (D.approximation t) = D.approximation t)
    (hr : oddReflection period q (D.residual t) = D.residual t)
    (u : SobolevSpace period (q+1)) (hu : oddReflection period (q+1) u = u) :
    oddReflection period q (D.pressure period hq t u) = D.pressure period hq t u := by
  have hh := correction_pressure_oddReflection period hq D t hG hL hQ hz hr u
  rwa [hu] at hh

end EulerInviscidCorrectionParity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Odd parity of the actual common correction and pressure assembled from finite genuine solutions. -/

noncomputable section

namespace EulerCorrectionAssembly

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerAllOrderCorrectionData EulerCylinderReflection
  EulerSobolevReflection EulerCorrectionParity EulerInviscidCorrectionParity

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The prescribed source's actual joint spatial-angular parities.
The metric and linear coefficients are even, the quadratic coefficient is odd,
and the approximate velocity and residual are odd as actual L² fields. -/
structure ParityData (A : Data period T) where
  /-- The actual pressure metric is even. -/
  metric : ∀ t x, (A.metric.coefficient t).coefficient (-x) =
    (A.metric.coefficient t).coefficient x
  /-- The actual linear coefficient is even. -/
  linear : ∀ t x, (A.linear.coefficient t).coefficient (-x) =
    (A.linear.coefficient t).coefficient x
  /-- Each actual quadratic coefficient is odd. -/
  quadratic : ∀ t i x, ((A.quadratic i).coefficient t).coefficient (-x) =
    -((A.quadratic i).coefficient t).coefficient x
  /-- The prescribed approximate velocity is an odd actual field. -/
  approximation : ∀ t, -reflection period (A.approximation.field t) = A.approximation.field t
  /-- The prescribed residual is an odd actual field. -/
  residual : ∀ t, -reflection period (A.residual.field t) = A.residual.field t

/-- Oddness of the actual common L² field forces oddness of every Sobolev realization. -/
theorem fieldTower_realization_odd (f : FieldTower period T)
    (hf : ∀ t, -reflection period (f.field t) = f.field t) (q : ℕ) (t : Icc (0 : ℝ) T) :
    oddReflection period q (f.realization q t) = f.realization q t := by
  apply value_injective period
  rw [value_oddReflection, f.value_eq]
  exact hf t

/-- Genuine PDE uniqueness makes every finite correction odd from the prescribed input parity. -/
theorem FiniteFamily.solution_odd (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (P : ParityData period A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    oddReflection period (q+1) (F.solution q hq t) = F.solution q hq t := by
  apply inviscid_correction_odd period hq T hT.le (A.atOrder period q)
    (C.stabilityBudget period q) P.metric P.linear P.quadratic
    (fieldTower_realization_odd period A.approximation P.approximation (q+1))
    (fieldTower_realization_odd period A.residual P.residual q) (F.solution q hq)
    (F.initial q hq) (F.equation q hq) _ (F.divergence q hq) t
  intro s
  change value period (A.approximation.realization (q+1) s) ∈
    divergenceFreeSpace period A.κ A.direction
  rw [A.approximation.value_eq]
  exact C.divergence s

/-- The actual assembled continuous L² correction is odd. -/
theorem FiniteFamily.commonPath_odd (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (P : ParityData period A) (t : Icc (0 : ℝ) T) :
    -reflection period (F.commonPath period t) = F.commonPath period t := by
  have h := congrArg (value period (q := 7)) (F.solution_odd period C P 6 le_rfl t)
  rw [value_oddReflection] at h
  exact h

/-- A continuous representative of an actual odd L² field is pointwise odd. -/
theorem continuous_representative_odd (u : LiftL2 period) (g : LiftDomain period → Vector3)
    (hu : -reflection period u = u) (hg : Continuous g)
    (hrep : (u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g) :
    ∀ x, g (-x) = -g x := by
  have hr : reflection period u = -u := by
    simpa only [neg_neg] using congrArg Neg.neg hu
  have ha : (fun x => g (-x)) =ᵐ[liftMeasure period] fun x => -g x := by
    filter_upwards [reflection_ae period u,
      (measurePreserving_reflection period).quasiMeasurePreserving.ae hrep,
      hrep, Lp.coeFn_neg u] with x h1 h2 h3 h4
    rw [hr] at h1
    rw [← h2, ← h3, ← h1, h4]
    rfl
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq ha (hg.comp continuous_neg) hg.neg)

/-- The canonical smooth correction is odd at every spatial and angular point. -/
theorem FiniteFamily.pointField_odd (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (P : ParityData period A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    F.pointField period t (-x) = -F.pointField period t x := by
  have hc : Continuous (F.pointField period t) :=
    EulerMetricTransport.smoothField_continuous period (F.pointField period t)
      (F.pointField_smooth period C t)
  exact continuous_representative_odd period (F.commonPath period t) (F.pointField period t)
    (F.commonPath_odd period C P t) hc (F.pointField_ae period t) x

/-- The actual signed coercive pressure is odd at every finite Sobolev order. -/
theorem FiniteFamily.signedPressurePath_odd (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (P : ParityData period A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    oddReflection period q (F.signedPressurePath period q hq t) =
      F.signedPressurePath period q hq t := by
  exact inviscid_correction_pressure_odd period hq (A.atOrder period q) t
    (P.metric t) (P.linear t) (P.quadratic t)
    (fieldTower_realization_odd period A.approximation P.approximation (q+1) t)
    (fieldTower_realization_odd period A.residual P.residual q t)
    (F.solution q hq t) (F.solution_odd period C P q hq t)

/-- The actual assembled signed pressure gradient is odd in L². -/
theorem FiniteFamily.commonPressure_odd (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (P : ParityData period A) (t : Icc (0 : ℝ) T) :
    -reflection period (F.commonPressure period t) = F.commonPressure period t := by
  have h := congrArg (value period (q := 6)) (F.signedPressurePath_odd period C P 6 le_rfl t)
  rw [value_oddReflection] at h
  exact h

/-- Every realization of the assembled correction tower is odd. -/
theorem FiniteFamily.fieldTower_odd (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (P : ParityData period A)
    (q : ℕ) (t : Icc (0 : ℝ) T) :
    oddReflection period q ((F.fieldTower period C).realization q t) =
      (F.fieldTower period C).realization q t :=
  fieldTower_realization_odd period (F.fieldTower period C) (F.commonPath_odd period C P) q t

/-- Every realization of the actual assembled signed pressure tower is odd. -/
theorem FiniteFamily.pressureTower_odd (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (P : ParityData period A)
    (q : ℕ) (t : Icc (0 : ℝ) T) :
    oddReflection period q ((F.pressureTower period C).realization q t) =
      (F.pressureTower period C).realization q t :=
  fieldTower_realization_odd period (F.pressureTower period C) (F.commonPressure_odd period C P) q t

end EulerCorrectionAssembly
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# One all-order correction from the actual small-drift construction

The finite solutions used here are `Budget.solution` from `AllOrderDriftFinite`.
Their existence is proved by the drift-aware finite-Sobolev solver.  The generic
assembly proves compatibility from their literal equations and uniqueness; it
does not require the coarse full-velocity shrinking-radius assumption.

The resulting single field retains the residual and target-error estimates at
every external cutoff and satisfies the actual equation in every finite Sobolev
order.  Smoothness asserted here is spatial smoothness, with a jointly continuous
representative and its genuine first time derivative.
-/

noncomputable section

namespace EulerAllOrderDriftCorrection

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSpatialSobolevInverse EulerCorrectionOperators
  EulerAllOrderCorrectionData EulerCorrectionAssembly EulerGevreyMetricEstimate
  EulerVolterraConvolution EulerInviscidSobolevEvolution EulerMetricTransport
  EulerTransportDerivatives EulerSobolevPointEvaluation EulerCylinderReflection
  EulerSobolevReflection EulerSobolevCoefficientPressure

open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The drift-aware finite solutions coincide under the actual Sobolev restriction. -/
theorem Budget.solution_compatible (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) :
    (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (B.solution period (q+1) (hq.trans (Nat.le_succ q))) = B.solution period q hq :=
  (B.family period).compatible period (B.comparisonData period) q hq

/-- The common continuous L² correction constructed by the small-drift solver. -/
def Budget.commonPath (B : Budget period hT A) : C(Icc (0 : ℝ) T, LiftL2 period) :=
  (B.family period).commonPath period

/-- Every actual drift-aware finite solution represents this same common field. -/
theorem Budget.solution_value_common (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q)
    (t : Icc (0 : ℝ) T) :
    value period (B.solution period q hq t) = B.commonPath period t :=
  (B.family period).value_common period (B.comparisonData period) q hq t

/-- The common correction has zero initial trace. -/
theorem Budget.commonPath_initial (B : Budget period hT A) :
    B.commonPath period ⟨0, le_rfl, hT.le⟩ = 0 :=
  (B.family period).commonPath_initial period

/-- The common correction satisfies the genuine closed lifted divergence constraint. -/
theorem Budget.commonPath_divergence (B : Budget period hT A) (t : Icc (0 : ℝ) T) :
    B.commonPath period t ∈ divergenceFreeSpace period A.κ A.direction :=
  (B.family period).commonPath_divergence period t

/-- The common L² path satisfies the actual projected correction equation. -/
theorem Budget.commonPath_hasDerivAt (B : Budget period hT A)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le (B.commonPath period))
      (value period (((A.atOrder period 6).coefficients period le_rfl).apply
        ⟨t, ht.1.le, ht.2.le⟩
        (B.solution period 6 le_rfl ⟨t, ht.1.le, ht.2.le⟩))) t :=
  (B.family period).commonPath_hasDerivAt period t ht

/-- An actual strong spatial jet of every order for the constructed common field. -/
def Budget.commonJet (B : Budget period hT A) (n : ℕ) (t : Icc (0 : ℝ) T) :
    SpatialJet period standardDirection n (B.commonPath period t) :=
  (B.family period).commonJet period (B.comparisonData period) n t

/-- The common correction, with genuine continuous Sobolev realizations at all orders. -/
def Budget.fieldTower (B : Budget period hT A) : FieldTower period T :=
  (B.family period).fieldTower period (B.comparisonData period)

/-- The tower's underlying field is exactly the constructed common correction. -/
theorem Budget.fieldTower_field (B : Budget period hT A) :
    (B.fieldTower period).field = B.commonPath period := rfl

/-- Every Sobolev realization of the common correction has zero initial data. -/
theorem Budget.fieldTower_initial (B : Budget period hT A) (q : ℕ) :
    (B.fieldTower period).realization q ⟨0, le_rfl, hT.le⟩ = 0 := by
  apply value_injective period
  calc
    value period ((B.fieldTower period).realization q ⟨0, le_rfl, hT.le⟩) =
        (B.fieldTower period).field ⟨0, le_rfl, hT.le⟩ :=
      (B.fieldTower period).value_eq q ⟨0, le_rfl, hT.le⟩
    _ = 0 := B.commonPath_initial period
    _ = value period (0 : SobolevSpace period q) := rfl

/-- A finite drift-aware solution equals the common tower's realization at its order. -/
theorem Budget.solution_eq_realization (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) :
    B.solution period q hq = (B.fieldTower period).realization (q+1) :=
  (B.family period).solution_eq_realization period (B.comparisonData period) q hq

/-- Both quantitative finite-solver bounds hold for the actual common realization.
The radius and residual envelope are the drift-aware input budgets. -/
theorem Budget.fieldTower_energy (B : Budget period hT A) (P : ℕ) (t : Icc (0 : ℝ) T) :
    energyNorm period P (by omega : P+6 ≤ (P+6)+1)
        (B.radius t) (B.metric.operatorPath period t)
        ((B.fieldTower period).realization ((P+6)+1) t) ≤
      2*(B.spatial (P+6) (by omega)).full.residual*
        Real.exp (3*B.growthCoefficient*t.val) ∧
    energyNorm period P (by omega : P+6 ≤ (P+6)+1)
        (B.radius t) (B.metric.operatorPath period t)
        ((B.fieldTower period).realization ((P+6)+1) t) ≤ B.delta/2 := by
  rw [← B.solution_eq_realization period (P+6) (by omega)]
  exact B.solution_energy period (P+6) (by omega) P (by omega) (by omega) t

/-- The constructed finite solution has its genuine time derivative in Hq. -/
theorem Budget.solution_sobolev_hasDerivAt (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => truncateOperator period q
      (extendPath T hT.le (B.solution period q hq) r))
      (((A.atOrder period q).coefficients period hq).apply
        ⟨t, ht.1.le, ht.2.le⟩ (B.solution period q hq ⟨t, ht.1.le, ht.2.le⟩)) t :=
  sobolev_hasDerivAt period T hT.le ((A.atOrder period q).coefficients period hq)
    (B.solution period q hq) ((B.family period).equation q hq) t ht

/-- Every finite Sobolev realization of the common correction satisfies the actual
projected nonlinear evolution, not merely an equation for an unrelated finite solve. -/
theorem Budget.fieldTower_hasDerivAt (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le ((B.fieldTower period).realization q))
      (((A.atOrder period q).coefficients period hq).apply
        ⟨t, ht.1.le, ht.2.le⟩
        ((B.fieldTower period).realization (q+1) ⟨t, ht.1.le, ht.2.le⟩)) t := by
  have hs := B.solution_sobolev_hasDerivAt period q hq t ht
  rw [B.solution_eq_realization period q hq] at hs
  have hpath := (B.fieldTower period).truncate period q
  have heq : (fun r => truncateOperator period q
      (extendPath T hT.le ((B.fieldTower period).realization (q+1)) r)) =
      extendPath T hT.le ((B.fieldTower period).realization q) := by
    funext r
    exact congrArg (fun f => f (projIcc 0 T hT.le r)) hpath
  rw [heq] at hs
  exact hs

/-- The common realization's actual derivative is the literal raw source plus signed pressure. -/
theorem Budget.fieldTower_hasDerivAt_pressure (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le ((B.fieldTower period).realization q))
      (-(A.atOrder period q).rawSource period hq ⟨t, ht.1.le, ht.2.le⟩
          ((B.fieldTower period).realization (q+1) ⟨t, ht.1.le, ht.2.le⟩) -
        coefficientSobolevOperator period (A.metric.jet q ⟨t, ht.1.le, ht.2.le⟩)
          ((A.atOrder period q).pressure period hq ⟨t, ht.1.le, ht.2.le⟩
            ((B.fieldTower period).realization (q+1) ⟨t, ht.1.le, ht.2.le⟩))) t := by
  simpa only [CorrectionData.source_sobolev, Data.atOrder] using
    B.fieldTower_hasDerivAt period q hq t ht

/-- Canonical bounded evaluation fixes a pointwise representative of the correction. -/
def Budget.pointField (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) : Vector3 :=
  (B.family period).pointField period t x

/-- The pointwise correction is an actual representative of the constructed L² field. -/
theorem Budget.pointField_ae (B : Budget period hT A) (t : Icc (0 : ℝ) T) :
    (B.commonPath period t : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      B.pointField period t :=
  (B.family period).pointField_ae period t

/-- The canonical correction vanishes pointwise at the initial time. -/
theorem Budget.pointField_initial (B : Budget period hT A) (x : LiftDomain period) :
    B.pointField period ⟨0, le_rfl, hT.le⟩ x = 0 := by
  change pointEvaluation period x
    (restrictOperator period (by omega : 3 ≤ 7)
      ((B.family period).solution 6 le_rfl ⟨0, le_rfl, hT.le⟩)) = 0
  simp only [(B.family period).initial, map_zero]

/-- The canonical correction is jointly continuous in time and the cylinder point. -/
theorem Budget.pointField_joint_continuous (B : Budget period hT A) :
    Continuous (B.pointField period).uncurry :=
  (B.family period).pointField_joint_continuous period

/-- The one common correction has a spatially smooth representative at every time. -/
theorem Budget.pointField_smooth (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (B.pointField period t) x) :=
  (B.family period).pointField_smooth period (B.comparisonData period) t x

/-- Its lifted divergence vanishes pointwise. -/
theorem Budget.pointField_divergence (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    (∑ i : Fin 3, (fieldDerivative period (coordinateDirection A.κ A.direction i)
      (B.pointField period t) x) i) = 0 :=
  (B.family period).pointField_divergence period (B.comparisonData period) t x

/-- Odd input data give an odd common correction by the proved PDE uniqueness. -/
theorem Budget.commonPath_odd (B : Budget period hT A) (P : ParityData period A)
    (t : Icc (0 : ℝ) T) :
    -reflection period (B.commonPath period t) = B.commonPath period t :=
  (B.family period).commonPath_odd period (B.comparisonData period) P t

/-- The actual common Sobolev realizations retain the prescribed odd parity. -/
theorem Budget.fieldTower_odd (B : Budget period hT A) (P : ParityData period A)
    (q : ℕ) (t : Icc (0 : ℝ) T) :
    oddReflection period q ((B.fieldTower period).realization q t) =
      (B.fieldTower period).realization q t :=
  (B.family period).fieldTower_odd period (B.comparisonData period) P q t

/-- The canonical spatially smooth correction is pointwise odd for odd input data. -/
theorem Budget.pointField_odd (B : Budget period hT A) (P : ParityData period A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    B.pointField period t (-x) = -B.pointField period t x :=
  (B.family period).pointField_odd period (B.comparisonData period) P t x

/-- The actual pointwise time derivative, obtained from the constructed Sobolev source. -/
def Budget.pointTimeDerivative (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) : Vector3 :=
  (B.family period).pointTimeDerivative period t x

/-- The correction's actual first time derivative is jointly continuous. -/
theorem Budget.pointTimeDerivative_joint_continuous (B : Budget period hT A) :
    Continuous (B.pointTimeDerivative period).uncurry :=
  (B.family period).pointTimeDerivative_joint_continuous period

/-- The actual time derivative equals the raw source and the signed pressure term. -/
theorem Budget.pointTimeDerivative_eq_pressure (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    B.pointTimeDerivative period t x = -(B.family period).pointRawSource period t x -
      (A.metric.coefficient t).coefficient x ((B.family period).pointPressure period t x) :=
  (B.family period).pointTimeDerivative_eq_pressure period t x

/-- The canonical common field has its genuine first time derivative at interior times. -/
theorem Budget.pointField_hasDerivAt (B : Budget period hT A)
    (x : LiftDomain period) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => B.pointField period (projIcc 0 T hT.le r) x)
      (B.pointTimeDerivative period ⟨t, ht.1.le, ht.2.le⟩ x) t :=
  (B.family period).pointField_hasDerivAt period x t ht

/-- The pointwise correction equation contains the actual raw source and signed pressure. -/
theorem Budget.pointField_hasDerivAt_pressure (B : Budget period hT A)
    (x : LiftDomain period) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => B.pointField period (projIcc 0 T hT.le r) x)
      (-(B.family period).pointRawSource period ⟨t, ht.1.le, ht.2.le⟩ x -
        (A.metric.coefficient ⟨t, ht.1.le, ht.2.le⟩).coefficient x
          ((B.family period).pointPressure period ⟨t, ht.1.le, ht.2.le⟩ x)) t :=
  (B.family period).pointField_hasDerivAt_pressure period x t ht

/-- Genuine coherent input bounds, with radius loss determined only by the actual
transport drift, construct one smooth spatial correction with all-cutoff energy
bounds and its actual finite-Sobolev evolution.  Finite existence, compatibility,
energy estimates and the correction equation are conclusions here. -/
theorem exists_smooth_lifted_correction (B : Budget period hT A) :
    ∃ (E : FieldTower period T)
      (g v : Icc (0 : ℝ) T → LiftDomain period → Vector3),
      E.field ⟨0, le_rfl, hT.le⟩ = 0 ∧
      (∀ t, E.field t ∈ divergenceFreeSpace period A.κ A.direction) ∧
      Continuous g.uncurry ∧
      (∀ t x, ContDiff ℝ ∞ (localFieldLift period (g t) x)) ∧
      (∀ t, (E.field t : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g t) ∧
      (∀ t x, (∑ i : Fin 3, (fieldDerivative period
        (coordinateDirection A.κ A.direction i) (g t) x) i) = 0) ∧
      Continuous v.uncurry ∧
      (∀ x t (ht : t ∈ Ioo 0 T),
        HasDerivAt (fun r => g (projIcc 0 T hT.le r) x)
          (v ⟨t, ht.1.le, ht.2.le⟩ x) t) ∧
      (∀ (P : ℕ) t,
        energyNorm period P (by omega : P+6 ≤ (P+6)+1)
            (B.radius t) (B.metric.operatorPath period t) (E.realization ((P+6)+1) t) ≤
          2*(B.spatial (P+6) (by omega)).full.residual*
            Real.exp (3*B.growthCoefficient*t.val) ∧
        energyNorm period P (by omega : P+6 ≤ (P+6)+1)
            (B.radius t) (B.metric.operatorPath period t) (E.realization ((P+6)+1) t) ≤
          B.delta/2) ∧
      ∀ (q : ℕ) (hq : 6 ≤ q) t (ht : t ∈ Ioo 0 T),
        HasDerivAt (extendPath T hT.le (E.realization q))
          (((A.atOrder period q).coefficients period hq).apply
            ⟨t, ht.1.le, ht.2.le⟩ (E.realization (q+1) ⟨t, ht.1.le, ht.2.le⟩)) t := by
  exact ⟨B.fieldTower period, B.pointField period, B.pointTimeDerivative period,
    B.commonPath_initial period,
    B.commonPath_divergence period, B.pointField_joint_continuous period,
    B.pointField_smooth period, B.pointField_ae period, B.pointField_divergence period,
    B.pointTimeDerivative_joint_continuous period, B.pointField_hasDerivAt period,
    B.fieldTower_energy period, B.fieldTower_hasDerivAt period⟩

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Pointwise parity and canonical normalization of the assembled actual pressure. -/

noncomputable section

namespace EulerGraphPressurePotential

open EulerLiftedGradientSpace

/-- The physical phase graph respects joint spatial and angular reflection. -/
theorem cylinderGraph_neg (period k : ℝ) (m x : Vector3) :
    cylinderGraph period k m (-x) = -cylinderGraph period k m x := by
  simp [cylinderGraph]

end EulerGraphPressurePotential

namespace EulerCanonicalGraphPotential

open EulerLiftedGradientSpace

/-- The canonical radial scalar potential of an odd vector field is even.
This identity does not need a choice of additive gauge or a potential-existence assumption. -/
theorem radialPotential_even (V : Vector3 → Vector3)
    (hV : ∀ x, V (-x) = -V x) (x : Vector3) :
    radialPotential V (-x) = radialPotential V x := by
  simp only [radialPotential, smul_neg, hV, inner_neg_neg]

end EulerCanonicalGraphPotential

namespace EulerCorrectionAssembly

open MeasureTheory Set EulerLiftedGradientSpace EulerAllOrderCorrectionData
  EulerGraphPressurePotential EulerCanonicalGraphPotential
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The canonical pressure representative is pointwise odd, as a consequence
of genuine PDE uniqueness and parity of the prescribed data. -/
theorem FiniteFamily.pointPressure_odd (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (P : ParityData period A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    F.pointPressure period t (-x) = -F.pointPressure period t x :=
  continuous_representative_odd period (F.commonPressure period t)
    (F.pointPressure period t) (F.commonPressure_odd period C P t)
    (Continuous.uncurry_left t (F.pointPressure_joint_continuous period))
    (F.pointPressure_ae period t) x

/-- The actual signed pressure-gradient vector on the physical phase graph is odd. -/
theorem FiniteFamily.graphPressure_odd (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (P : ParityData period A) (k : ℝ)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    F.graphPressure period k t (-x) = -F.graphPressure period k t x := by
  unfold FiniteFamily.graphPressure
  rw [cylinderGraph_neg, F.pointPressure_odd period C P, smul_neg]

/-- The origin-normalized scalar pressure is even at every time.
In particular parity is an exact identity, not merely equality modulo a constant. -/
theorem FiniteFamily.normalizedGraphPotential_even (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (P : ParityData period A) (k : ℝ)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    F.normalizedGraphPotential period k t (-x) =
      F.normalizedGraphPotential period k t x :=
  radialPotential_even _ (F.graphPressure_odd period C P k t) x

/-- Any smooth potential of the same graph field agrees with the canonical
radial potential after subtracting its value at the origin. -/
theorem FiniteFamily.normalizedGraphPotential_eq_sub (F : FiniteFamily period hT A)
    (k : ℝ) (t : Icc (0 : ℝ) T) (q : Vector3 → ℝ)
    (hq : ContDiff ℝ ∞ q)
    (hgrad : ∀ x, gradient q x = F.graphPressure period k t x) (x : Vector3) :
    F.normalizedGraphPotential period k t x = q x - q 0 :=
  radialPotential_eq_sub _
    (Continuous.uncurry_left t (F.graphPressure_joint_continuous period k)) q hq hgrad x

/-- The constructed scalar pressure is the unique smooth potential of its
graph field with the prescribed zero value at the origin. -/
theorem FiniteFamily.normalizedGraphPotential_unique (F : FiniteFamily period hT A)
    (k : ℝ) (t : Icc (0 : ℝ) T) (q : Vector3 → ℝ)
    (hq : ContDiff ℝ ∞ q)
    (hgrad : ∀ x, gradient q x = F.graphPressure period k t x) (hq0 : q 0 = 0) :
    F.normalizedGraphPotential period k t = q := by
  funext x
  rw [F.normalizedGraphPotential_eq_sub period k t q hq hgrad x, hq0, sub_zero]

end EulerCorrectionAssembly
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual common pressure and a canonically normalized scalar graph pressure
constructed from all-order drift-aware input budgets. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerAllOrderCorrectionData EulerCorrectionAssembly EulerGraphPressurePotential
  EulerMetricTransport EulerCylinderReflection EulerSobolevReflection EulerCorrectionOperators
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The actual signed L² pressure of the family constructed from drift-aware budgets. -/
def Budget.commonPressure (B : Budget period hT A) :
    C(Icc (0 : ℝ) T, LiftL2 period) :=
  (B.family period).commonPressure period

/-- Every constructed finite signed pressure realizes this same common L² pressure. -/
theorem Budget.signedPressurePath_value_common (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period ((B.family period).signedPressurePath period q hq t) =
      B.commonPressure period t :=
  (B.family period).signedPressurePath_value_common period (B.comparisonData period) q hq t

/-- The constructed pressure lies in the genuine closed lifted gradient space. -/
theorem Budget.commonPressure_gradient (B : Budget period hT A) (t : Icc (0 : ℝ) T) :
    B.commonPressure period t ∈ gradientSpace period A.κ A.direction :=
  (B.family period).commonPressure_gradient period t

/-- Actual continuous Sobolev realizations at every order of the same constructed pressure. -/
def Budget.pressureTower (B : Budget period hT A) : FieldTower period T :=
  (B.family period).pressureTower period (B.comparisonData period)

/-- The all-order tower represents exactly the pressure selected from the finite construction. -/
theorem Budget.pressureTower_value (B : Budget period hT A)
    (q : ℕ) (t : Icc (0 : ℝ) T) :
    value period ((B.pressureTower period).realization q t) = B.commonPressure period t :=
  (B.pressureTower period).value_eq q t

/-- Evaluating the genuine finite-order pressure solver on the constructed correction
gives exactly the corresponding realization of the common pressure tower. -/
theorem Budget.pressure_eq_realization (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    (A.atOrder period q).pressure period hq t (B.solution period q hq t) =
      (B.pressureTower period).realization q t :=
  congrArg (fun f => f t)
    ((B.family period).signedPressurePath_eq_realization period (B.comparisonData period) q hq)

/-- Bounded Sobolev evaluation fixes a canonical pointwise representative of the pressure. -/
def Budget.pointPressure (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) : Vector3 :=
  (B.family period).pointPressure period t x

/-- The canonical representative agrees almost everywhere with the actual constructed pressure. -/
theorem Budget.pointPressure_ae (B : Budget period hT A) (t : Icc (0 : ℝ) T) :
    (B.commonPressure period t : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      B.pointPressure period t :=
  (B.family period).pointPressure_ae period t

/-- The selected actual pressure representative is jointly continuous, including endpoint times. -/
theorem Budget.pointPressure_joint_continuous (B : Budget period hT A) :
    Continuous (B.pointPressure period).uncurry :=
  (B.family period).pointPressure_joint_continuous period

/-- The same pressure representative is smooth in all cylinder coordinates at every time. -/
theorem Budget.pointPressure_smooth (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (B.pointPressure period t) x) :=
  (B.family period).pointPressure_smooth period (B.comparisonData period) t x

/-- The actual graph pressure-gradient vector field of the constructed correction. -/
def Budget.graphPressure (B : Budget period hT A) (k : ℝ)
    (t : Icc (0 : ℝ) T) (x : Vector3) : Vector3 :=
  A.κ • B.pointPressure period t (cylinderGraph period k A.direction x)

/-- The actual graph vector field is jointly continuous in time and space. -/
theorem Budget.graphPressure_joint_continuous (B : Budget period hT A) (k : ℝ) :
    Continuous (B.graphPressure period k).uncurry :=
  (B.family period).graphPressure_joint_continuous period k

/-- Reciprocal-frequency graph restriction of the actual pressure has a genuine smooth potential. -/
theorem Budget.graphPressure_has_potential (B : Budget period hT A)
    (k : ℝ) (hk : k * A.κ = 1) (t : Icc (0 : ℝ) T) :
    ∃ q : Vector3 → ℝ, ContDiff ℝ ∞ q ∧
      ∀ x, gradient q x = B.graphPressure period k t x :=
  (B.family period).graphPressure_has_potential period (B.comparisonData period) k hk t

/-- The scalar graph pressure constructed by radial integration, with its additive gauge fixed at zero. -/
def Budget.normalizedGraphPotential (B : Budget period hT A) (k : ℝ)
    (t : Icc (0 : ℝ) T) (x : Vector3) : ℝ :=
  (B.family period).normalizedGraphPotential period k t x

/-- The constructed scalar pressure vanishes at the origin at every time. -/
theorem Budget.normalizedGraphPotential_zero (B : Budget period hT A)
    (k : ℝ) (t : Icc (0 : ℝ) T) : B.normalizedGraphPotential period k t 0 = 0 :=
  (B.family period).normalizedGraphPotential_zero period k t

/-- Fixing the gauge by the same radial formula at every time preserves joint continuity. -/
theorem Budget.normalizedGraphPotential_joint_continuous (B : Budget period hT A) (k : ℝ) :
    Continuous (B.normalizedGraphPotential period k).uncurry :=
  (B.family period).normalizedGraphPotential_joint_continuous period k

/-- The actual normalized scalar pressure is spatially smooth on each time slice. -/
theorem Budget.normalizedGraphPotential_smooth (B : Budget period hT A)
    (k : ℝ) (hk : k * A.κ = 1) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (B.normalizedGraphPotential period k t) :=
  (B.family period).normalizedGraphPotential_smooth period (B.comparisonData period) k hk t

/-- Its actual scalar gradient is precisely the signed pressure from the constructed correction. -/
theorem Budget.normalizedGraphPotential_gradient (B : Budget period hT A)
    (k : ℝ) (hk : k * A.κ = 1) (t : Icc (0 : ℝ) T) (x : Vector3) :
    gradient (B.normalizedGraphPotential period k t) x =
      A.κ • B.pointPressure period t (cylinderGraph period k A.direction x) :=
  (B.family period).normalizedGraphPotential_gradient period (B.comparisonData period) k hk t x

/-- No second normalized smooth potential can represent the same actual graph pressure. -/
theorem Budget.normalizedGraphPotential_unique (B : Budget period hT A)
    (k : ℝ) (t : Icc (0 : ℝ) T) (q : Vector3 → ℝ)
    (hq : ContDiff ℝ ∞ q)
    (hgrad : ∀ x, gradient q x = B.graphPressure period k t x) (hq0 : q 0 = 0) :
    B.normalizedGraphPotential period k t = q :=
  (B.family period).normalizedGraphPotential_unique period k t q hq hgrad hq0

/-- Prescribed odd data produce an odd actual common pressure gradient. -/
theorem Budget.commonPressure_odd (B : Budget period hT A) (P : ParityData period A)
    (t : Icc (0 : ℝ) T) :
    -reflection period (B.commonPressure period t) = B.commonPressure period t :=
  (B.family period).commonPressure_odd period (B.comparisonData period) P t

/-- Oddness holds pointwise for the canonical pressure representative. -/
theorem Budget.pointPressure_odd (B : Budget period hT A) (P : ParityData period A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    B.pointPressure period t (-x) = -B.pointPressure period t x :=
  (B.family period).pointPressure_odd period (B.comparisonData period) P t x

/-- The signed pressure gradient remains odd after physical phase-graph restriction. -/
theorem Budget.graphPressure_odd (B : Budget period hT A) (P : ParityData period A)
    (k : ℝ) (t : Icc (0 : ℝ) T) (x : Vector3) :
    B.graphPressure period k t (-x) = -B.graphPressure period k t x :=
  (B.family period).graphPressure_odd period (B.comparisonData period) P k t x

/-- The same canonical normalization makes the scalar graph pressure exactly even. -/
theorem Budget.normalizedGraphPotential_even (B : Budget period hT A) (P : ParityData period A)
    (k : ℝ) (t : Icc (0 : ℝ) T) (x : Vector3) :
    B.normalizedGraphPotential period k t (-x) = B.normalizedGraphPotential period k t x :=
  (B.family period).normalizedGraphPotential_even period (B.comparisonData period) P k t x

/-- The all-order drift-aware input budget constructs a common actual pressure,
a jointly continuous smooth spatial representative, and a canonically normalized
smooth scalar graph potential. No correction solution or pressure is assumed. -/
theorem exists_normalized_pressure (B : Budget period hT A) (k : ℝ) (hk : k * A.κ = 1) :
    ∃ (p : Icc (0 : ℝ) T → LiftDomain period → Vector3)
      (Q : Icc (0 : ℝ) T → Vector3 → ℝ),
      (∀ t, (B.commonPressure period t : LiftDomain period → Vector3) =ᵐ[liftMeasure period] p t) ∧
      Continuous p.uncurry ∧
      (∀ t x, ContDiff ℝ ∞ (localFieldLift period (p t) x)) ∧
      Continuous Q.uncurry ∧ (∀ t, Q t 0 = 0) ∧
      (∀ t, ContDiff ℝ ∞ (Q t)) ∧
      ∀ t x, gradient (Q t) x = A.κ • p t (cylinderGraph period k A.direction x) :=
  ⟨B.pointPressure period, B.normalizedGraphPotential period k,
    B.pointPressure_ae period, B.pointPressure_joint_continuous period,
    B.pointPressure_smooth period, B.normalizedGraphPotential_joint_continuous period k,
    B.normalizedGraphPotential_zero period k, B.normalizedGraphPotential_smooth period k hk,
    B.normalizedGraphPotential_gradient period k hk⟩

/-- With parity of the prescribed data, the same constructed pressure representative
is odd and its canonically normalized scalar graph potential is even. -/
theorem exists_odd_normalized_pressure (B : Budget period hT A) (P : ParityData period A)
    (k : ℝ) (hk : k * A.κ = 1) :
    ∃ (p : Icc (0 : ℝ) T → LiftDomain period → Vector3)
      (Q : Icc (0 : ℝ) T → Vector3 → ℝ),
      (∀ t, (B.commonPressure period t : LiftDomain period → Vector3) =ᵐ[liftMeasure period] p t) ∧
      Continuous p.uncurry ∧
      (∀ t x, ContDiff ℝ ∞ (localFieldLift period (p t) x)) ∧
      (∀ t x, p t (-x) = -p t x) ∧
      Continuous Q.uncurry ∧ (∀ t, Q t 0 = 0) ∧
      (∀ t, ContDiff ℝ ∞ (Q t)) ∧ (∀ t x, Q t (-x) = Q t x) ∧
      ∀ t x, gradient (Q t) x = A.κ • p t (cylinderGraph period k A.direction x) :=
  ⟨B.pointPressure period, B.normalizedGraphPotential period k,
    B.pointPressure_ae period, B.pointPressure_joint_continuous period,
    B.pointPressure_smooth period, B.pointPressure_odd period P,
    B.normalizedGraphPotential_joint_continuous period k, B.normalizedGraphPotential_zero period k,
    B.normalizedGraphPotential_smooth period k hk, B.normalizedGraphPotential_even period P k,
    B.normalizedGraphPotential_gradient period k hk⟩

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Adding the actual correction removes a genuine approximate-solution residual. -/

noncomputable section

namespace EulerCorrectionResidualCancellation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerQuadraticSource EulerVolterraConvolution
  EulerInviscidSobolevEvolution EulerSobolevCoefficientPressure
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited Sobolev group structure for exact residual cancellation. -/
local instance residualSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The inherited real Sobolev module structure for exact residual cancellation. -/
local instance residualSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual linear coefficient plus the full transport-and-algebraic quadratic nonlinearity. -/
def nonlinearity {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T)
    (u : SobolevSpace period (q+1)) : SobolevSpace period q :=
  coefficientSobolevOperator period (D.linear.jet t) (truncateOperator period q u) +
    (D.coefficients period hq).quadratic t u u

/-- The actual raw correction source is exactly the prescribed residual plus the full nonlinear increment about the prescribed approximation. -/
theorem rawSource_eq_residual_increment {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T) (e : SobolevSpace period (q+1)) :
    D.rawSource period hq t e = D.residual t +
      nonlinearity period D hq t (D.approximation t+e) -
      nonlinearity period D hq t (D.approximation t) := by
  let B := (D.coefficients period hq).quadratic t
  let A := (coefficientSobolevOperator period (D.linear.jet t)).comp (truncateOperator period q)
  change D.residual t + linearize B A (D.approximation t) e + B e e =
    D.residual t + (A (D.approximation t+e) + B (D.approximation t+e) (D.approximation t+e)) -
      (A (D.approximation t) + B (D.approximation t) (D.approximation t))
  simp only [linearize_apply,map_add,add_apply]
  abel

/-- The signed approximate and correction equations cancel the residual and add their actual pressures. -/
theorem residual_cancellation {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T)
    (e : SobolevSpace period (q+1)) (pa : SobolevSpace period q) :
    (D.residual t-nonlinearity period D hq t (D.approximation t)-
        coefficientSobolevOperator period (D.metric.jet t) pa) +
      (-D.rawSource period hq t e-
        coefficientSobolevOperator period (D.metric.jet t) (D.pressure period hq t e)) =
      -nonlinearity period D hq t (D.approximation t+e)-
        coefficientSobolevOperator period (D.metric.jet t) (pa+D.pressure period hq t e) := by
  rw [rawSource_eq_residual_increment period D hq t e,map_add]
  abel

/-- The actual continuous corrected path is the prescribed approximation plus the constructed error. -/
def correctedPath {q : ℕ} {T : ℝ} (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) :
    C(Icc (0 : ℝ) T,SobolevSpace period (q+1)) := D.approximation+e

/-- A zero initial correction preserves the actual initial field. -/
theorem correctedPath_initial {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) (he : e ⟨0,le_rfl,hT⟩=0) :
    correctedPath period D e ⟨0,le_rfl,hT⟩=D.approximation ⟨0,le_rfl,hT⟩ := by
  change D.approximation ⟨0,le_rfl,hT⟩+e ⟨0,le_rfl,hT⟩=_
  rw [he,add_zero]

/-- The corrected path retains the genuine lifted divergence constraint by addition in its closed subspace. -/
theorem correctedPath_divergenceFree {q : ℕ} {T : ℝ}
    (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (he : ∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) (t : Icc (0 : ℝ) T) :
    value period (correctedPath period D e t) ∈ divergenceFreeSpace period D.κ D.direction :=
  (divergenceFreeSpace period D.κ D.direction).add_mem (hz t) (he t)

/-- Adding a genuine approximate pressure to the actual correction pressure preserves membership in the lifted gradient space. -/
theorem corrected_pressure_mem_gradient {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T)
    (e : SobolevSpace period (q+1)) (pa : SobolevSpace period q)
    (hpa : value period pa ∈ gradientSpace period D.κ D.direction) :
    value period (pa+D.pressure period hq t e) ∈ gradientSpace period D.κ D.direction :=
  (gradientSpace period D.κ D.direction).add_mem hpa (D.pressure_mem_gradient period hq t e)

/-- Actual approximate and correction derivatives give the zero-residual nonlinear equation for their sum, with the sum of their genuine pressures. -/
theorem correctedPath_hasDerivAt {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (pa : C(Icc (0 : ℝ) T,SobolevSpace period q)) (t : ℝ) (ht : t ∈ Ioo 0 T)
    (hz : HasDerivAt (fun r => truncateOperator period q (extendPath T hT D.approximation r))
      (D.residual ⟨t,ht.1.le,ht.2.le⟩-
        nonlinearity period D hq ⟨t,ht.1.le,ht.2.le⟩ (D.approximation ⟨t,ht.1.le,ht.2.le⟩)-
        coefficientSobolevOperator period (D.metric.jet ⟨t,ht.1.le,ht.2.le⟩) (pa ⟨t,ht.1.le,ht.2.le⟩)) t)
    (he : HasDerivAt (fun r => truncateOperator period q (extendPath T hT e r))
      (-D.rawSource period hq ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩)-
        coefficientSobolevOperator period (D.metric.jet ⟨t,ht.1.le,ht.2.le⟩)
          (D.pressure period hq ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩))) t) :
    HasDerivAt (fun r => truncateOperator period q (extendPath T hT (correctedPath period D e) r))
      (-nonlinearity period D hq ⟨t,ht.1.le,ht.2.le⟩ (correctedPath period D e ⟨t,ht.1.le,ht.2.le⟩)-
        coefficientSobolevOperator period (D.metric.jet ⟨t,ht.1.le,ht.2.le⟩)
          (pa ⟨t,ht.1.le,ht.2.le⟩+D.pressure period hq ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩))) t := by
  have h := (hz.add he).congr_deriv
    (residual_cancellation period D hq ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩) (pa ⟨t,ht.1.le,ht.2.le⟩))
  convert h using 1 <;> rfl

end EulerCorrectionResidualCancellation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual residual cancellation for the constructed all-order correction

The drift-aware budget constructs the correction.  A separate, explicit input
below identifies the prescribed residual with the residual of the actual
approximation and its pressure.  Only after supplying that identity do we assert
that the corrected field solves the zero-residual lifted equation.

These results concern the genuine Sobolev paths and coefficients of `Data`.
They neither construct the approximate packet nor identify arbitrary coefficients
with the physical Euler equation in parent-flow coordinates.
-/

noncomputable section

namespace EulerAllOrderDriftCorrection

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerAllOrderCorrectionData EulerCorrectionAssembly EulerCorrectionOperators
  EulerCorrectionResidualCancellation EulerVolterraConvolution
  EulerSobolevCoefficientPressure EulerGevreyMetricEstimate

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The prescribed residual is the actual residual of the approximation with
this genuine all-order pressure.  This is a condition on the input approximation,
not an existence or equation assumption about the constructed correction. -/
structure ApproximationResidual (hT : 0 < T) (A : Data period T) where
  /-- The actual approximate pressure gradient, with coherent Sobolev realizations. -/
  pressure : FieldTower period T
  /-- The approximate pressure belongs to the same lifted gradient space. -/
  gradient : ∀ t, pressure.field t ∈ gradientSpace period A.κ A.direction
  /-- The literal residual identity holds at every finite construction order. -/
  equation : ∀ (q : ℕ) (hq : 6 ≤ q) t (ht : t ∈ Ioo 0 T),
    HasDerivAt (extendPath T hT.le (A.approximation.realization q))
      (A.residual.realization q ⟨t, ht.1.le, ht.2.le⟩ -
        nonlinearity period (A.atOrder period q) hq ⟨t, ht.1.le, ht.2.le⟩
          (A.approximation.realization (q+1) ⟨t, ht.1.le, ht.2.le⟩) -
        coefficientSobolevOperator period (A.metric.jet q ⟨t, ht.1.le, ht.2.le⟩)
          (pressure.realization q ⟨t, ht.1.le, ht.2.le⟩)) t

/-- The approximation plus the actually constructed correction, in every order. -/
def Budget.correctedFieldTower (B : Budget period hT A) : FieldTower period T where
  field := A.approximation.field + B.commonPath period
  realization q := A.approximation.realization q + (B.fieldTower period).realization q
  value_eq q t := by
    change value period (A.approximation.realization q t) +
      value period ((B.fieldTower period).realization q t) =
        A.approximation.field t + B.commonPath period t
    exact congrArg₂ (· + ·) (A.approximation.value_eq q t)
      ((B.fieldTower period).value_eq q t)

/-- The total pressure is the given approximate pressure plus the constructed
signed correction pressure, with no independent choice at different orders. -/
def Budget.correctedPressureTower (B : Budget period hT A)
    (R : ApproximationResidual period hT A) : FieldTower period T where
  field := R.pressure.field + (B.pressureTower period).field
  realization q := R.pressure.realization q + (B.pressureTower period).realization q
  value_eq q t := by
    change value period (R.pressure.realization q t) +
      value period ((B.pressureTower period).realization q t) =
        R.pressure.field t + (B.pressureTower period).field t
    rw [R.pressure.value_eq, (B.pressureTower period).value_eq]

/-- The corrected field has exactly the prescribed initial field at every order. -/
theorem Budget.correctedFieldTower_initial (B : Budget period hT A) (q : ℕ) :
    (B.correctedFieldTower period).realization q ⟨0, le_rfl, hT.le⟩ =
      A.approximation.realization q ⟨0, le_rfl, hT.le⟩ := by
  change A.approximation.realization q ⟨0, le_rfl, hT.le⟩ +
    (B.fieldTower period).realization q ⟨0, le_rfl, hT.le⟩ = _
  rw [B.fieldTower_initial period, add_zero]

/-- Addition preserves the actual closed lifted divergence constraint. -/
theorem Budget.correctedFieldTower_divergence (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) :
    (B.correctedFieldTower period).field t ∈ divergenceFreeSpace period A.κ A.direction :=
  (divergenceFreeSpace period A.κ A.direction).add_mem
    (B.divergence t) (B.commonPath_divergence period t)

/-- The total pressure remains an actual lifted gradient. -/
theorem Budget.correctedPressureTower_gradient (B : Budget period hT A)
    (R : ApproximationResidual period hT A) (t : Icc (0 : ℝ) T) :
    (B.correctedPressureTower period R).field t ∈ gradientSpace period A.κ A.direction :=
  (gradientSpace period A.κ A.direction).add_mem (R.gradient t)
    ((B.family period).commonPressure_gradient period t)

/-- The exact solution differs from the approximation by precisely the small
correction, retaining both proved energy bounds at every external cutoff. -/
theorem Budget.correctedFieldTower_error_energy (B : Budget period hT A)
    (P : ℕ) (t : Icc (0 : ℝ) T) :
    energyNorm period P (by omega : P+6 ≤ (P+6)+1)
        (B.radius t) (B.metric.operatorPath period t)
        ((B.correctedFieldTower period).realization ((P+6)+1) t -
          A.approximation.realization ((P+6)+1) t) ≤
      2*(B.spatial (P+6) (by omega)).full.residual*
        Real.exp (3*B.growthCoefficient*t.val) ∧
    energyNorm period P (by omega : P+6 ≤ (P+6)+1)
        (B.radius t) (B.metric.operatorPath period t)
        ((B.correctedFieldTower period).realization ((P+6)+1) t -
          A.approximation.realization ((P+6)+1) t) ≤ B.delta/2 := by
  have heq : (B.correctedFieldTower period).realization ((P+6)+1) t -
      A.approximation.realization ((P+6)+1) t =
      (B.fieldTower period).realization ((P+6)+1) t := by
    change (A.approximation.realization ((P+6)+1) t +
      (B.fieldTower period).realization ((P+6)+1) t) -
      A.approximation.realization ((P+6)+1) t = _
    abel
  rw [heq]
  exact B.fieldTower_energy period P t

/-- The input residual identity and the proved correction equation give the
actual zero-residual nonlinear equation, with the actual total pressure.
There is no assumption of existence or an energy bound for the correction. -/
theorem Budget.correctedFieldTower_hasDerivAt (B : Budget period hT A)
    (R : ApproximationResidual period hT A) (q : ℕ) (hq : 6 ≤ q)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le ((B.correctedFieldTower period).realization q))
      (-nonlinearity period (A.atOrder period q) hq ⟨t, ht.1.le, ht.2.le⟩
        ((B.correctedFieldTower period).realization (q+1) ⟨t, ht.1.le, ht.2.le⟩) -
        coefficientSobolevOperator period (A.metric.jet q ⟨t, ht.1.le, ht.2.le⟩)
          ((B.correctedPressureTower period R).realization q ⟨t, ht.1.le, ht.2.le⟩)) t := by
  have he := B.fieldTower_hasDerivAt_pressure period q hq t ht
  have hz := R.equation q hq t ht
  have hcancel := residual_cancellation period (A.atOrder period q) hq
    ⟨t, ht.1.le, ht.2.le⟩
    ((B.fieldTower period).realization (q+1) ⟨t, ht.1.le, ht.2.le⟩)
    (R.pressure.realization q ⟨t, ht.1.le, ht.2.le⟩)
  have hsum := (hz.add he).congr_deriv hcancel
  have hp := B.pressure_eq_realization period q hq ⟨t, ht.1.le, ht.2.le⟩
  rw [B.solution_eq_realization period q hq] at hp
  rw [hp] at hsum
  exact hsum

/-- A single coherent exact lifted solution and total pressure are constructed
from the drift budget and the literal approximate residual identity. -/
theorem exists_exact_lifted_solution (B : Budget period hT A)
    (R : ApproximationResidual period hT A) :
    ∃ (Z Q : FieldTower period T),
      (∀ q, Z.realization q ⟨0, le_rfl, hT.le⟩ =
        A.approximation.realization q ⟨0, le_rfl, hT.le⟩) ∧
      (∀ t, Z.field t ∈ divergenceFreeSpace period A.κ A.direction) ∧
      (∀ t, Q.field t ∈ gradientSpace period A.κ A.direction) ∧
      (∀ (P : ℕ) t,
        energyNorm period P (by omega : P+6 ≤ (P+6)+1)
            (B.radius t) (B.metric.operatorPath period t)
            (Z.realization ((P+6)+1) t - A.approximation.realization ((P+6)+1) t) ≤
          2*(B.spatial (P+6) (by omega)).full.residual*
            Real.exp (3*B.growthCoefficient*t.val) ∧
        energyNorm period P (by omega : P+6 ≤ (P+6)+1)
            (B.radius t) (B.metric.operatorPath period t)
            (Z.realization ((P+6)+1) t - A.approximation.realization ((P+6)+1) t) ≤ B.delta/2) ∧
      ∀ (q : ℕ) (hq : 6 ≤ q) t (ht : t ∈ Ioo 0 T),
        HasDerivAt (extendPath T hT.le (Z.realization q))
          (-nonlinearity period (A.atOrder period q) hq ⟨t, ht.1.le, ht.2.le⟩
            (Z.realization (q+1) ⟨t, ht.1.le, ht.2.le⟩) -
            coefficientSobolevOperator period (A.metric.jet q ⟨t, ht.1.le, ht.2.le⟩)
              (Q.realization q ⟨t, ht.1.le, ht.2.le⟩)) t := by
  exact ⟨B.correctedFieldTower period, B.correctedPressureTower period R,
    B.correctedFieldTower_initial period, B.correctedFieldTower_divergence period,
    B.correctedPressureTower_gradient period R, B.correctedFieldTower_error_energy period,
    B.correctedFieldTower_hasDerivAt period R⟩

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual supported subspace of ordinary spatial L²

Support is imposed on genuine Bochner L² functions by the closed kernel of
identity minus measurable-set projection. This gives a complete Hilbert space
for localized propagators and keeps the support restriction explicit.
-/

noncomputable section

namespace EulerLpSupportedSubspace

open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal

variable {α V : Type*} [MeasurableSpace α] (μ : Measure α)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set α) (hS : MeasurableSet S)

/-- The actual measurable-set cutoff on a Bochner L² function. -/
def cutoff (u : Lp V 2 μ) : Lp V 2 μ :=
  ((Lp.memLp u).indicator hS).toLp (S.indicator u)

omit [InnerProductSpace ℝ V] in
/-- Its representative is the literal indicator product. -/
theorem cutoff_ae (u : Lp V 2 μ) : cutoff μ S hS u =ᵐ[μ] S.indicator u :=
  ((Lp.memLp u).indicator hS).coeFn_toLp

omit [InnerProductSpace ℝ V] in
/-- Measurable-set projection is norm-decreasing. -/
theorem cutoff_norm (u : Lp V 2 μ) : ‖cutoff μ S hS u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutoff_ae μ S hS u] with x hx
  rw [hx]
  by_cases hs : x ∈ S
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs, norm_zero]
    exact norm_nonneg _

/-- The actual cutoff is linear. -/
def cutoffLinear : Lp V 2 μ →ₗ[ℝ] Lp V 2 μ where
  toFun := cutoff μ S hS
  map_add' u v := by
    apply Lp.ext
    filter_upwards [cutoff_ae μ S hS (u+v), cutoff_ae μ S hS u, cutoff_ae μ S hS v,
      Lp.coeFn_add u v, Lp.coeFn_add (cutoff μ S hS u) (cutoff μ S hS v)] with x huv hu hv ha hc
    simp only [Pi.add_apply] at ha hc
    rw [huv, hc, hu, hv]
    by_cases hs : x ∈ S
    · simp only [indicator_of_mem hs, ha]
    · simp only [indicator_of_notMem hs, add_zero]
  map_smul' r u := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [cutoff_ae μ S hS (r • u), cutoff_ae μ S hS u,
      Lp.coeFn_smul r u, Lp.coeFn_smul r (cutoff μ S hS u)] with x hru hu ha hc
    simp only [Pi.smul_apply] at ha hc
    rw [hru, hc, hu]
    by_cases hs : x ∈ S
    · simp only [indicator_of_mem hs, ha]
    · simp only [indicator_of_notMem hs, smul_zero]

/-- The supported-set projection as a genuine bounded linear map. -/
def cutoffOperator : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  (cutoffLinear μ S hS).mkContinuous 1 (fun u => by
    change ‖cutoff μ S hS u‖ ≤ (1 : ℝ)*‖u‖
    simpa only [one_mul] using cutoff_norm μ S hS u)

/-- The localized Hilbert subspace is a closed kernel. -/
def supportedSpace : Submodule ℝ (Lp V 2 μ) :=
  (ContinuousLinearMap.id ℝ (Lp V 2 μ) - cutoffOperator μ S hS).ker

/-- Membership is fixedness under actual measurable-set projection. -/
theorem mem_supportedSpace_iff (u : Lp V 2 μ) :
    u ∈ supportedSpace μ S hS ↔ u = cutoff μ S hS u := by
  change u - cutoff μ S hS u = 0 ↔ _
  exact sub_eq_zero

/-- Membership is exactly almost-everywhere vanishing outside the given set. -/
theorem mem_supportedSpace_ae (u : Lp V 2 μ) :
    u ∈ supportedSpace μ S hS ↔ ∀ᵐ x ∂μ, x ∉ S → u x = 0 := by
  rw [mem_supportedSpace_iff]
  constructor
  · intro hu
    have he : u =ᵐ[μ] S.indicator u := by
      conv_lhs => rw [hu]
      exact cutoff_ae μ S hS u
    filter_upwards [he] with x hx hs
    rw [hx, indicator_of_notMem hs]
  · intro hu
    apply Lp.ext
    filter_upwards [cutoff_ae μ S hS u, hu] with x hx ho
    rw [hx]
    by_cases hs : x ∈ S
    · exact (indicator_of_mem hs u).symm
    · rw [indicator_of_notMem hs]
      exact ho hs

/-- The support condition is closed in the actual L² norm. -/
theorem supportedSpace_closed : IsClosed (supportedSpace (V := V) μ S hS : Set (Lp V 2 μ)) :=
  (ContinuousLinearMap.id ℝ (Lp V 2 μ) - cutoffOperator μ S hS).isClosed_ker

instance [CompleteSpace V] : CompleteSpace (supportedSpace (V := V) μ S hS) :=
  (supportedSpace_closed μ S hS).completeSpace_coe

/-- Every cutoff output belongs to the supported subspace. -/
theorem cutoff_mem (u : Lp V 2 μ) : cutoff μ S hS u ∈ supportedSpace μ S hS := by
  apply (mem_supportedSpace_ae μ S hS _).2
  filter_upwards [cutoff_ae μ S hS u] with x hx hs
  rw [hx, indicator_of_notMem hs]

/-- Actual projection from full spatial L² to its supported Hilbert subspace. -/
def projection : Lp V 2 μ →L[ℝ] supportedSpace (V := V) μ S hS :=
  (cutoffOperator μ S hS).codRestrict (supportedSpace μ S hS) (cutoff_mem μ S hS)

/-- The projection has norm at most one. -/
theorem projection_norm : ‖projection (V := V) μ S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  change ‖cutoff μ S hS u‖ ≤ (1 : ℝ)*‖u‖
  simpa only [one_mul] using cutoff_norm μ S hS u

/-- Inclusion after projection fixes every already supported field. -/
theorem projection_supported (u : supportedSpace (V := V) μ S hS) :
    projection μ S hS (u : Lp V 2 μ) = u := by
  apply Subtype.ext
  exact ((mem_supportedSpace_iff μ S hS (u : Lp V 2 μ)).1 u.property).symm

end EulerLpSupportedSubspace
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual coefficient multiplication on supported spatial L²

Bounded continuous coefficient fields act on the closed supported subspace of
ordinary spatial L². Crucially, the operator norm can be bounded using only
coefficient values on the support set. Thus the localized (H3) propagator
bound is retained without any estimate outside its stated region.
-/

noncomputable section


namespace EulerLpSupportedMultiplier

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerLiftedPressure
  EulerLpSupportedSubspace
open scoped BoundedContinuousFunction

variable {α V : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] (μ : Measure α)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set α) (hS : MeasurableSet S)

abbrev Field := α →ᵇ (V →L[ℝ] V)

/-- The ordinary full-space L² coefficient multiplier. -/
def full (A : Field (α := α) (V := V)) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  coefficientOperator A A.continuous.aestronglyMeasurable ‖A‖₊ A.norm_coe_le_norm

/-- Its representative is actual pointwise multiplication. -/
theorem full_ae (A : Field (α := α) (V := V)) (u : Lp V 2 μ) :
    full μ A u =ᵐ[μ] fun x => A x (u x) :=
  coefficientOperator_ae A A.continuous.aestronglyMeasurable ‖A‖₊ A.norm_coe_le_norm u

/-- Coefficient multiplication cannot enlarge support. -/
theorem full_mem (A : Field (α := α) (V := V)) (u : supportedSpace (V := V) μ S hS) :
    full μ A (u : Lp V 2 μ) ∈ supportedSpace μ S hS := by
  apply (mem_supportedSpace_ae μ S hS _).2
  filter_upwards [full_ae μ A (u : Lp V 2 μ),
    (mem_supportedSpace_ae μ S hS (u : Lp V 2 μ)).1 u.property] with x ha hu hs
  rw [ha, hu hs, map_zero]

/-- The genuine coefficient operator on the supported Hilbert space. -/
def operator (A : Field (α := α) (V := V)) :
    supportedSpace (V := V) μ S hS →L[ℝ] supportedSpace (V := V) μ S hS :=
  ((full μ A).comp (supportedSpace μ S hS).subtypeL).codRestrict
    (supportedSpace μ S hS) (full_mem μ S hS A)

/-- The supported operator retains the actual pointwise representative. -/
theorem operator_ae (A : Field (α := α) (V := V)) (u : supportedSpace (V := V) μ S hS) :
    ((operator μ S hS A u : supportedSpace μ S hS) : Lp V 2 μ) =ᵐ[μ]
      fun x => A x ((u : Lp V 2 μ) x) := full_ae μ A u

/-- The actual L² bound only requires control on the set supporting the input. -/
theorem operator_apply_norm_le (A : Field (α := α) (V := V)) (C : ℝ)
    (hbound : ∀ x ∈ S, ‖A x‖ ≤ C) (u : supportedSpace (V := V) μ S hS) :
    ‖operator μ S hS A u‖ ≤ C*‖u‖ := by
  change ‖full μ A (u : Lp V 2 μ)‖ ≤ C*‖(u : Lp V 2 μ)‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [full_ae μ A (u : Lp V 2 μ),
    (mem_supportedSpace_ae μ S hS (u : Lp V 2 μ)).1 u.property] with x ha hu
  rw [ha]
  by_cases hx : x ∈ S
  · exact ((A x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hbound x hx) (norm_nonneg _))
  · rw [hu hx, map_zero, norm_zero, mul_zero]

/-- The localized coefficient bound is the genuine supported-space operator bound. -/
theorem operator_norm_le (A : Field (α := α) (V := V)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ S, ‖A x‖ ≤ C) : ‖operator μ S hS A‖ ≤ C :=
  opNorm_le_bound _ hC (operator_apply_norm_le μ S hS A C hbound)

/-- Equality on the supporting set suffices for equality of the actual operators. -/
theorem operator_congr_on (A B : Field (α := α) (V := V))
    (hAB : ∀ x ∈ S, A x = B x) : operator μ S hS A = operator μ S hS B := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [full_ae μ A (u : Lp V 2 μ), full_ae μ B (u : Lp V 2 μ),
    (mem_supportedSpace_ae μ S hS (u : Lp V 2 μ)).1 u.property] with x ha hb hu
  change (full μ A (u : Lp V 2 μ)) x = (full μ B (u : Lp V 2 μ)) x
  rw [ha,hb]
  by_cases hx : x ∈ S
  · rw [hAB x hx]
  · rw [hu hx, map_zero, map_zero]

/-- Addition of coefficient fields is actual addition of supported multipliers. -/
theorem operator_add (A B : Field (α := α) (V := V)) :
    operator μ S hS (A+B) = operator μ S hS A + operator μ S hS B := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change full μ (A+B) (u : Lp V 2 μ) = full μ A (u : Lp V 2 μ) + full μ B (u : Lp V 2 μ)
  apply Lp.ext
  filter_upwards [full_ae μ (A+B) (u : Lp V 2 μ), full_ae μ A (u : Lp V 2 μ),
    full_ae μ B (u : Lp V 2 μ), Lp.coeFn_add (full μ A (u : Lp V 2 μ)) (full μ B (u : Lp V 2 μ))]
    with x hab ha hb hs
  simp only [Pi.add_apply] at hs
  rw [hab,hs,ha,hb]
  rfl

/-- Scalar multiplication commutes with the actual supported multiplier. -/
theorem operator_smul (r : ℝ) (A : Field (α := α) (V := V)) :
    operator μ S hS (r • A) = r • operator μ S hS A := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change full μ (r • A) (u : Lp V 2 μ) = r • full μ A (u : Lp V 2 μ)
  apply Lp.ext
  filter_upwards [full_ae μ (r • A) (u : Lp V 2 μ), full_ae μ A (u : Lp V 2 μ),
    Lp.coeFn_smul r (full μ A (u : Lp V 2 μ))] with x hra ha hs
  simp only [Pi.smul_apply] at hs
  rw [hra,hs,ha]
  rfl

/-- Pointwise composition of fields is actual operator composition. -/
theorem operator_mul (A B : Field (α := α) (V := V)) :
    operator μ S hS (A*B) = (operator μ S hS A).comp (operator μ S hS B) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change full μ (A*B) (u : Lp V 2 μ) = full μ A (full μ B (u : Lp V 2 μ))
  apply Lp.ext
  filter_upwards [full_ae μ (A*B) (u : Lp V 2 μ), full_ae μ A (full μ B (u : Lp V 2 μ)),
    full_ae μ B (u : Lp V 2 μ)] with x hab ha hb
  rw [hab,ha,hb]
  rfl

/-- The identity field gives the identity on the supported space. -/
theorem operator_one : operator μ S hS (1 : Field (α := α) (V := V)) =
    ContinuousLinearMap.id ℝ (supportedSpace μ S hS) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [full_ae μ (1 : Field (α := α) (V := V)) (u : Lp V 2 μ)] with x hx
  exact hx

/-- Coefficient-to-operator lifting is a genuine bounded linear map. -/
def operatorMap : Field (α := α) (V := V) →L[ℝ]
    (supportedSpace (V := V) μ S hS →L[ℝ] supportedSpace (V := V) μ S hS) where
  toLinearMap :=
    { toFun := operator μ S hS
      map_add' := operator_add μ S hS
      map_smul' := operator_smul μ S hS }
  cont := AddMonoidHomClass.continuous_of_bound
    ({ toFun := operator μ S hS
       map_add' := operator_add μ S hS
       map_smul' := operator_smul μ S hS } : Field (α := α) (V := V) →ₗ[ℝ] _)
    1 (fun A => by
      change ‖operator μ S hS A‖ ≤ (1 : ℝ)*‖A‖
      rw [one_mul]
      exact operator_norm_le μ S hS A ‖A‖ (norm_nonneg A) (fun x _ => A.norm_coe_le_norm x))

end EulerLpSupportedMultiplier
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The ordinary three-dimensional solenoidal space for the mean inverse

This is the actual Lebesgue L² space on R³. Its solenoidal subspace is defined
by orthogonality to genuine compactly supported smooth gradients, and the weak
divergence test characterization is proved. The projected coefficient inverse
below acts on this space, rather than on the lifted cylinder used by the
oscillatory correction construction.
-/

noncomputable section

namespace EulerMeanSolenoidal

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerCoerciveProjection
  EulerLiftedPressure
open scoped ContDiff ENNReal NNReal

abbrev L2 := MeasureTheory.Lp Space 2 (volume : Measure Space)

theorem contDiff_gradient {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (gradient φ) := by
  exact (toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.comp
    (hφ.fderiv_right (m := ∞) (by simp))

theorem compactSupport_gradient {φ : Space → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (gradient φ) := by
  exact (hφ.fderiv (𝕜 := ℝ)).comp_left (map_zero (toDual ℝ Space).symm)

theorem gradient_memLp {φ : Space → ℝ}
    (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    MemLp (gradient φ) 2 (volume : Measure Space) :=
  (contDiff_gradient hs).continuous.memLp_of_hasCompactSupport (compactSupport_gradient hc)

def testGradient (φ : Space → ℝ) (hc : HasCompactSupport φ)
    (hs : ContDiff ℝ ∞ φ) : L2 :=
  (gradient_memLp hc hs).toLp (gradient φ)

theorem testGradient_ae (φ : Space → ℝ) (hc : HasCompactSupport φ)
    (hs : ContDiff ℝ ∞ φ) : testGradient φ hc hs =ᵐ[volume] gradient φ :=
  (gradient_memLp hc hs).coeFn_toLp

def gradientGenerators : Set L2 :=
  {g | ∃ φ : Space → ℝ, HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧
    g =ᵐ[volume] gradient φ}

def gradientSpace : Submodule ℝ L2 :=
  (Submodule.span ℝ gradientGenerators).topologicalClosure

theorem gradientSpace_closed : IsClosed (gradientSpace : Set L2) :=
  (Submodule.span ℝ gradientGenerators).isClosed_topologicalClosure

instance : CompleteSpace gradientSpace := gradientSpace_closed.completeSpace_coe

def solenoidalSpace : Submodule ℝ L2 := gradientSpace.orthogonal

instance : CompleteSpace solenoidalSpace :=
  gradientSpace.isClosed_orthogonal.completeSpace_coe

theorem testGradient_mem (φ : Space → ℝ) (hc : HasCompactSupport φ)
    (hs : ContDiff ℝ ∞ φ) : testGradient φ hc hs ∈ gradientSpace :=
  (Submodule.span ℝ gradientGenerators).le_topologicalClosure
    (Submodule.subset_span ⟨φ, hc, hs, testGradient_ae φ hc hs⟩)

theorem weak_divergence_test {u : L2} (hu : u ∈ solenoidalSpace)
    (φ : Space → ℝ) (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    ∫ x, ⟪gradient φ x, u x⟫_ℝ = 0 := by
  have h := hu (testGradient φ hc hs) (testGradient_mem φ hc hs)
  rw [MeasureTheory.L2.inner_def] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [testGradient_ae φ hc hs] with x hx
  rw [hx]

/-- Orthogonality is equivalent to the ordinary distributional divergence test. -/
theorem mem_solenoidal_iff (u : L2) : u ∈ solenoidalSpace ↔
    ∀ φ : Space → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      ∫ x, ⟪gradient φ x, u x⟫_ℝ = 0 := by
  constructor
  · exact fun hu => weak_divergence_test hu
  · intro hu
    let K := (innerSL ℝ u).ker
    have hg : Submodule.span ℝ gradientGenerators ≤ K := by
      apply Submodule.span_le.2
      rintro g ⟨φ, hc, hs, hg⟩
      change ⟪u, g⟫_ℝ = 0
      rw [real_inner_comm, MeasureTheory.L2.inner_def]
      calc
        (∫ x, ⟪g x, u x⟫_ℝ) = ∫ x, ⟪gradient φ x, u x⟫_ℝ := by
          apply integral_congr_ae
          filter_upwards [hg] with x hx
          rw [hx]
        _ = 0 := hu φ hc hs
    have hclosure : gradientSpace ≤ K :=
      (Submodule.span ℝ gradientGenerators).topologicalClosure_minimal hg
        (innerSL ℝ u).isClosed_ker
    intro g hg
    rw [real_inner_comm]
    exact hclosure hg

def solenoidalProjection : L2 →L[ℝ] L2 := solenoidalSpace.starProjection

theorem solenoidalProjection_mem (u : L2) :
    solenoidalProjection u ∈ solenoidalSpace := solenoidalSpace.starProjection_apply_mem u

theorem solenoidalProjection_norm_le : ‖solenoidalProjection‖ ≤ 1 :=
  solenoidalSpace.starProjection_norm_le

theorem solenoidalProjection_apply_norm_le (u : L2) : ‖solenoidalProjection u‖ ≤ ‖u‖ :=
  solenoidalSpace.norm_starProjection_apply_le u

theorem solenoidal_orthogonal : solenoidalSpace.orthogonal = gradientSpace :=
  gradientSpace.orthogonal_orthogonal

/-- The pressure component of the ordinary Helmholtz decomposition. -/
theorem sub_solenoidalProjection_mem_gradient (u : L2) :
    u - solenoidalProjection u ∈ gradientSpace := by
  rw [← solenoidal_orthogonal]
  exact solenoidalSpace.sub_starProjection_mem_orthogonal u

theorem solenoidalProjection_eq_zero_iff (u : L2) :
    solenoidalProjection u = 0 ↔ u ∈ gradientSpace := by
  change u ∈ solenoidalSpace.starProjection.ker ↔ u ∈ gradientSpace
  rw [Submodule.ker_starProjection, solenoidal_orthogonal]

theorem pressure_pairing_zero {p u : L2} (hp : p ∈ gradientSpace)
    (hu : u ∈ solenoidalSpace) : ⟪p, u⟫_ℝ = 0 := hu p hp

section ClassicalFields

open EulerVectorCalculus

/-- Classical integration by parts against a compact smooth test, on R³. -/
theorem gradient_test_integration_by_parts (u : Space → Space)
    (hu : ContDiff ℝ ∞ u) (φ : Space → ℝ)
    (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪gradient φ x, u x⟫_ℝ) = -∫ x, φ x * divergence u x := by
  let ui (i : Fin 3) (x : Space) := u x i
  have hui (i : Fin 3) : ContDiff ℝ ∞ (ui i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hu
  have hi₁ (i : Fin 3) : Integrable (fun x => partialDerivative φ i x * ui i x) :=
    ((contDiff_partialDerivative φ hs i).continuous.mul (hui i).continuous).integrable_of_hasCompactSupport
        ((hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_right)
  have hi₂ (i : Fin 3) : Integrable (fun x => φ x * partialDerivative (ui i) i x) :=
    (hs.continuous.mul (contDiff_partialDerivative _ (hui i) i).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  have hibp (i : Fin 3) : (∫ x, partialDerivative φ i x * ui i x) =
      -∫ x, φ x * partialDerivative (ui i) i x := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure Space)) (v := EuclideanSpace.single i 1)
      (hi₁ i) (hi₂ i)
      ((hs.continuous.mul (hui i).continuous).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ => (hs.differentiable (by simp)).differentiableAt)
      (fun x _ => ((hui i).differentiable (by simp)).differentiableAt)
    change (∫ x, φ x * partialDerivative (ui i) i x) =
      -∫ x, partialDerivative φ i x * ui i x at h
    linarith
  have hinner (x : Space) : ⟪gradient φ x, u x⟫_ℝ =
      ∑ i : Fin 3, partialDerivative φ i x * ui i x := by
    rw [inner_gradient_left]
    have hre : ∑ i : Fin 3, u x i • (EuclideanSpace.single i 1 : Space) = u x := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (u x)
    calc
      fderiv ℝ φ x (u x) =
          fderiv ℝ φ x (∑ i : Fin 3, u x i • EuclideanSpace.single i 1) :=
        congrArg (fderiv ℝ φ x) hre.symm
      _ = ∑ i : Fin 3, partialDerivative φ i x * ui i x := by
        simp only [map_sum, map_smul, smul_eq_mul, partialDerivative, ui, mul_comm]
  have hdiv (x : Space) : φ x * divergence u x =
      ∑ i : Fin 3, φ x * partialDerivative (ui i) i x := by
    rw [divergence_eq_coordinate_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact (fderiv_coordinate u x ((hu.differentiable (by simp)).differentiableAt)
      i (EuclideanSpace.single i 1)).symm
  simp_rw [hinner, hdiv]
  rw [integral_finsetSum _ (fun i _ => hi₁ i),
    integral_finsetSum _ (fun i _ => hi₂ i)]
  simp only [hibp, Finset.sum_neg_distrib]

/-- A classical divergence-free L² field lies in the actual closed mean space. -/
theorem smooth_mem_solenoidal (u : Space → Space) (hu : ContDiff ℝ ∞ u)
    (hLp : MemLp u 2 (volume : Measure Space))
    (hdiv : ∀ x, divergence u x = 0) : hLp.toLp u ∈ solenoidalSpace := by
  apply (mem_solenoidal_iff _).2
  intro φ hc hs
  calc
    (∫ x, ⟪gradient φ x, hLp.toLp u x⟫_ℝ) = ∫ x, ⟪gradient φ x, u x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp] with x hx
      rw [hx]
    _ = -∫ x, φ x * divergence u x := gradient_test_integration_by_parts u hu φ hc hs
    _ = 0 := by simp only [hdiv, mul_zero, integral_zero, neg_zero]

/-- In particular, every smooth L² curl is solenoidal in the ordinary space. -/
theorem curl_mem_solenoidal (ψ : Fin 3 → Space → ℝ)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hLp : MemLp (curl ψ) 2 (volume : Measure Space)) :
    hLp.toLp (curl ψ) ∈ solenoidalSpace :=
  smooth_mem_solenoidal (curl ψ) (contDiff_curl ψ hψ) hLp (divergence_curl ψ hψ)

end ClassicalFields

section CoefficientInverse

variable (A : Space → Space →L[ℝ] Space)
  (hA : AEStronglyMeasurable A (volume : Measure Space))
  (C : ℝ≥0) (hbound : ∀ x, ‖A x‖ ≤ C)
  (c : ℝ) (hc : 0 < c)
  (hpositive : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ)

/-- The concrete inverse of the projected ordinary-space coefficient multiplier. -/
def metricInverse : solenoidalSpace →L[ℝ] solenoidalSpace :=
  projectedInverse solenoidalSpace (coefficientOperator A hA C hbound) c hc
    (coefficientOperator_coercive A hA C hbound c hpositive)

theorem metricInverse_equation (f : solenoidalSpace) :
    solenoidalSpace.orthogonalProjectionOnto
      (coefficientOperator A hA C hbound
        (metricInverse A hA C hbound c hc hpositive f : L2)) = f :=
  projectedOperator_inverse_apply solenoidalSpace (coefficientOperator A hA C hbound)
    c hc (coefficientOperator_coercive A hA C hbound c hpositive) f

theorem metricInverse_norm_le : ‖metricInverse A hA C hbound c hc hpositive‖ ≤ c⁻¹ :=
  projectedInverse_norm_le solenoidalSpace (coefficientOperator A hA C hbound)
    c hc (coefficientOperator_coercive A hA C hbound c hpositive)

include hc hpositive in
/-- A forcing in the ambient L² space has one solenoidal solution of the
projected metric equation. No inverse or solution is supplied as an input. -/
theorem existsUnique_metric_solution (f : L2) :
    ∃! u : solenoidalSpace,
      solenoidalSpace.orthogonalProjectionOnto (coefficientOperator A hA C hbound (u : L2)) =
        solenoidalSpace.orthogonalProjectionOnto f :=
  existsUnique_projected_solution solenoidalSpace (coefficientOperator A hA C hbound)
    c hc (coefficientOperator_coercive A hA C hbound c hpositive) f

/-- The residual of the solved projected equation is a genuine weak gradient. -/
theorem metric_solution_residual_gradient (f : L2) (u : solenoidalSpace)
    (hu : solenoidalSpace.orthogonalProjectionOnto
      (coefficientOperator A hA C hbound (u : L2)) =
        solenoidalSpace.orthogonalProjectionOnto f) :
    f - coefficientOperator A hA C hbound (u : L2) ∈ gradientSpace := by
  apply (solenoidalProjection_eq_zero_iff _).1
  change solenoidalSpace.starProjection
    (f - coefficientOperator A hA C hbound (u : L2)) = 0
  rw [map_sub]
  have h := congrArg (fun v : solenoidalSpace => (v : L2)) hu
  change solenoidalSpace.starProjection (coefficientOperator A hA C hbound (u : L2)) =
    solenoidalSpace.starProjection f at h
  rw [h, sub_self]

end CoefficientInverse

end EulerMeanSolenoidal
end
end EulerChunkUnit


