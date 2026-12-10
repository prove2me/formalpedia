-- Prove2me | Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
-- name    : EulerChunk3641_008d
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T06:52:56.046978+00:00
-- url     : https://prove2.me/theorems/d1d92eb6-40c3-593f-9a1a-63d2011b94b8
-- title:
--   Euler blowup chunk 008d (#3641)
-- statement:
--   Chunk 008d of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_23.hex_26.Def_EulerChunk3641_005
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.ContinuousMap.Algebra

import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_be.hex_b0.Def_EulerChunk3641_008b
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
section EulerChunkUnit

/-!
# Genuine cylinder Sobolev jets and smooth representatives from mixed L² orbits

The parameter orbit is the actual R³×R covering action on cylinder L². Every
angular derivative is retained. Its genuine strong derivatives construct the
existing Sobolev arrays and a smooth representative; no spatial regularity of
the solution is assumed separately.
-/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerPressureSpatialRegularity EulerMetricTransport
  EulerLpCylinderTranslation EulerCylinderSobolevSpace EulerParameterWordGevrey
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- Smoothness of the actual full mixed L² translation orbit. -/
abbrev SmoothOrbit (u : LiftL2 period) : Prop :=
  ContDiff ℝ ∞ (fun a : LiftTangent => translate period a u)

/-- The actual L² derivative in a covering-space direction. -/
def orbitDerivative (u : LiftL2 period) (v : LiftTangent) : LiftL2 period :=
  fderiv ℝ (fun a : LiftTangent => translate period a u) 0 v

/-- An actual orbit derivative transforms by actual cylinder translation. -/
theorem orbitDerivative_translation (u : LiftL2 period) (hu : SmoothOrbit period u)
    (v a : LiftTangent) :
    translate period a (orbitDerivative period u v) =
      fderiv ℝ (fun b : LiftTangent => translate period b u) a v := by
  have h := EulerIsometricAction.hasFDerivAt_all (translate period) (translate_add period) u
    (fderiv ℝ (fun b : LiftTangent => translate period b u) 0)
    ((hu.differentiable (by simp) (0 : LiftTangent)).hasFDerivAt) a
  exact (congrArg (fun D : LiftTangent →L[ℝ] LiftL2 period => D v) h.fderiv).symm

theorem orbitDerivative_smooth (u : LiftL2 period) (hu : SmoothOrbit period u) (v : LiftTangent) :
    SmoothOrbit period (orbitDerivative period u v) := by
  have he : (fun a : LiftTangent => translate period a (orbitDerivative period u v)) =
      fun a : LiftTangent => fderiv ℝ (fun b : LiftTangent => translate period b u) a v :=
    funext (fun a => orbitDerivative_translation period u hu v a)
  change ContDiff ℝ ∞ _
  rw [he]
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- These derivatives are exactly the existing strong cylinder directional derivatives. -/
theorem orbitDerivative_hasDerivAt (u : LiftL2 period) (hu : SmoothOrbit period u) (v : LiftTangent) :
    HasDerivAt (fun t : ℝ => EulerLiftedGradientSpace.translation period (translationPath period v t) u)
      (orbitDerivative period u v) 0 := by
  have h := (hu.differentiable (by simp) (0 : LiftTangent)).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hd := h.comp_hasDerivAt_of_eq (0 : ℝ) ht (by simp)
  exact hd

/-- Every finite tree of genuine mixed strong derivatives is constructed. -/
def spatialJet (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) :
    SpatialJet period standardDirection q u :=
  match q with
  | 0 => .zero u
  | n+1 => .succ
      (fun i => orbitDerivative period u (standardDirection i))
      (fun i => spatialJet n (orbitDerivative period u (standardDirection i))
        (orbitDerivative_smooth period u hu (standardDirection i)))
      (fun i => orbitDerivative_hasDerivAt period u hu (standardDirection i))

/-- The exact fixed-Hq jet sum equals the full mixed word base norm, with no dimension factor. -/
theorem spatialJet_norm (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) :
    (spatialJet period q u hu).sobolevNorm =
      baseSize standardDirection q (fun a : LiftTangent => translate period a u) 0 := by
  induction q generalizing u with
  | zero => simp only [spatialJet,SpatialJet.sobolevNorm,baseSize_zero,translate_zero]
  | succ q ih =>
    rw [baseSize_succ standardDirection q _ hu]
    change ‖u‖ + ∑ i, (spatialJet period q (orbitDerivative period u (standardDirection i))
      (orbitDerivative_smooth period u hu (standardDirection i))).sobolevNorm = _
    rw [translate_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _hi
    rw [ih]
    congr 1
    funext a
    exact orbitDerivative_translation period u hu (standardDirection i) a

/-- Actual mixed orbit smoothness supplies an existing genuine cylinder Sobolev element. -/
def sobolev (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) : SobolevSpace period q :=
  ofJet period (spatialJet period q u hu)

@[simp] theorem sobolev_value (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) :
    value period (sobolev period q u hu) = u := value_ofJet period _

/-- The existing reconstruction theorem now applies to actual full mixed translation derivatives. -/
theorem exists_smooth_representative (u : LiftL2 period) (hu : SmoothOrbit period u) :
    ∃ g : LiftDomain period → Space,
      (∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) ∧
      (u : LiftDomain period → Space) =ᵐ[liftMeasure period] g :=
  EulerSmoothPressureRepresentative.exists_smooth_representative period u (fun q => spatialJet period q u hu)

/-- A genuine smooth cylinder representative of the solved L² field. -/
def representative (u : LiftL2 period) (hu : SmoothOrbit period u) : LiftDomain period → Space :=
  Classical.choose (exists_smooth_representative period u hu)

theorem representative_smooth (u : LiftL2 period) (hu : SmoothOrbit period u) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (representative period u hu) x) :=
  (Classical.choose_spec (exists_smooth_representative period u hu)).1 x

theorem representative_ae (u : LiftL2 period) (hu : SmoothOrbit period u) :
    (u : LiftDomain period → Space) =ᵐ[liftMeasure period] representative period u hu :=
  (Classical.choose_spec (exists_smooth_representative period u hu)).2

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual cylinder Sobolev arrays of smooth mixed translation orbits

Every coordinate is the literal L² derivative in its ordered spatial/angular
word. The complete Sobolev norm is bounded by the exact finite word sum, and
uniform-time mixed orbit regularity yields a continuous Sobolev path.
-/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerPressureSpatialRegularity
  EulerLpCylinderTranslation EulerCylinderSobolevSpace EulerParameterWordGevrey
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- Iterating a genuine orbit derivative equals the next actual tensor derivative. -/
theorem iteratedFDeriv_orbitDerivative (u : LiftL2 period) (hu : SmoothOrbit period u)
    (v : LiftTangent) (n : ℕ) (a : LiftTangent) (m : Fin n → LiftTangent) :
    iteratedFDeriv ℝ n (fun b : LiftTangent => translate period b (orbitDerivative period u v)) a m =
      iteratedFDeriv ℝ (n+1) (fun b : LiftTangent => translate period b u) a (Fin.snoc m v) := by
  let F : LiftTangent → LiftL2 period := fun b => translate period b u
  have h := (ContinuousLinearMap.apply ℝ (LiftL2 period) v).iteratedFDeriv_comp_left
    (hu.fderiv_right (m := ∞) (by simp)).contDiffAt (x := a) (i := n) ENat.LEInfty.out
  have he := congrArg (fun G => G m) h
  change iteratedFDeriv ℝ n (fun b => fderiv ℝ F b v) a m =
    iteratedFDeriv ℝ n (fderiv ℝ F) a m v at he
  have horbit : (fun b : LiftTangent => translate period b (orbitDerivative period u v)) =
      fun b : LiftTangent => fderiv ℝ F b v := funext (fun b => orbitDerivative_translation period u hu v b)
  rw [horbit,he,iteratedFDeriv_succ_apply_right]
  simp only [Fin.init_snoc,Fin.snoc_last]
  rfl

/-- Each actual strong jet word is its ordered mixed derivative in the true L² orbit. -/
theorem spatialJet_word (n q : ℕ) (hn : n ≤ q) (u : LiftL2 period)
    (hu : SmoothOrbit period u) (w : Fin n → Fin 4) :
    (spatialJet period q u hu).word w =
      wordDerivative standardDirection (fun a : LiftTangent => translate period a u) w 0 := by
  induction n generalizing q u with
  | zero => simp only [SpatialJet.word_zero,wordDerivative_zero,translate_zero]
  | succ n ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [spatialJet,SpatialJet.word_succ]
      rw [ih q (by omega) (orbitDerivative period u (standardDirection (w (Fin.last n))))
        (orbitDerivative_smooth period u hu (standardDirection (w (Fin.last n)))) (Fin.init w)]
      unfold wordDerivative
      rw [iteratedFDeriv_orbitDerivative period u hu]
      congr 1
      change Fin.snoc (Fin.init (fun j => standardDirection (w j)))
        (standardDirection (w (Fin.last n))) = (fun j => standardDirection (w j))
      exact Fin.snoc_init_self (fun j => standardDirection (w j))

/-- The actual coordinates of the complete Sobolev realization. -/
theorem sobolev_coordinate (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u)
    (w : SobolevWord q) :
    (sobolev period q u hu).val w =
      wordDerivative standardDirection (fun a : LiftTangent => translate period a u) w.2 0 :=
  spatialJet_word period w.1.val q (Nat.le_of_lt_succ w.1.isLt) u hu w.2

/-- A complete Sobolev norm is controlled by the genuine fixed-order word sum. -/
theorem sobolev_norm_le_baseSize (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) :
    ‖sobolev period q u hu‖ ≤ baseSize standardDirection q (fun a : LiftTangent => translate period a u) 0 := by
  change ‖(sobolev period q u hu).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (baseSize_nonneg _ _ _ _)).2
  intro w
  rw [sobolev_coordinate]
  calc
    _ ≤ wordSum standardDirection (fun a : LiftTangent => translate period a u) w.1.val 0 :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ w.2)
    _ ≤ _ := Finset.single_le_sum (fun n _ => wordSum_nonneg _ _ n _) (Finset.mem_range.mpr w.1.isLt)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Every time slice inherits genuine full mixed orbit smoothness. -/
theorem path_evaluation_smooth (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p)) (t : K) :
    SmoothOrbit period (p t) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K,LiftL2 period)) (F := LiftL2 period) (ContinuousMap.evalCLM ℝ t)).comp hp

/-- A time-slice word is evaluation of the actual uniform-time derivative word. -/
theorem path_word_evaluation (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p))
    {n : ℕ} (w : Fin n → Fin 4) (t : K) :
    wordDerivative standardDirection (fun a : LiftTangent => translate period a (p t)) w 0 =
      wordDerivative standardDirection (fun a : LiftTangent => pathTranslate period a p) w 0 t := by
  have h := (ContinuousMap.evalCLM ℝ t : C(K,LiftL2 period) →L[ℝ] LiftL2 period).iteratedFDeriv_comp_left
    (hp.contDiffAt (x := (0 : LiftTangent))) (i := n) ENat.LEInfty.out
  exact congrArg (fun D => D (fun j => standardDirection (w j))) h

/-- Genuine uniform-time mixed regularity gives continuity in every complete Sobolev norm. -/
theorem path_sobolev_continuous (q : ℕ) (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p)) :
    Continuous (fun t => sobolev period q (p t) (path_evaluation_smooth period p hp t)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  have he : (fun t => (sobolev period q (p t) (path_evaluation_smooth period p hp t)).val w) =
      fun t => wordDerivative standardDirection (fun a : LiftTangent => pathTranslate period a p) w.2 0 t := by
    funext t
    rw [sobolev_coordinate,path_word_evaluation period p hp]
  change Continuous (fun t => (sobolev period q (p t) (path_evaluation_smooth period p hp t)).val w)
  rw [he]
  exact (wordDerivative standardDirection (fun a : LiftTangent => pathTranslate period a p) w.2 0).continuous

/-- The actual continuous Sobolev path. -/
def sobolevPath (q : ℕ) (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p)) : C(K,SobolevSpace period q) :=
  ⟨fun t => sobolev period q (p t) (path_evaluation_smooth period p hp t),path_sobolev_continuous period q p hp⟩

@[simp] theorem sobolevPath_value (q : ℕ) (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p)) (t : K) :
    value period (sobolevPath period q p hp t) = p t := sobolev_value period q _ _


end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine closed-interval derivatives lift through injective bounded embeddings. -/

noncomputable section

namespace EulerInjectivePathDerivative

open Set MeasureTheory EulerVolterraConvolution EulerIntegralPathLimit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A continuous stronger-space derivative is genuine even at the interval endpoints. -/
theorem hasDerivWithinAt_of_injective_map (L : E →L[ℝ] F) (hL : Function.Injective L)
    (T : ℝ) (hT : 0 ≤ T) (u f : C(Icc (0 : ℝ) T,E))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => L (extendPath T hT u r))
      (L (extendPath T hT f t)) t) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT u) (f t) (Icc (0 : ℝ) T) t := by
  have heq := integral_equation_of_injective_map L hL T hT u f hd
  have hg := ((extendPath_continuous T hT f).integral_hasStrictDerivAt 0 (t : ℝ)).hasDerivAt.const_add
    (u ⟨0,le_rfl,hT⟩)
  have hg' := hg.hasDerivWithinAt (s := Icc (0 : ℝ) T)
  rw [show extendPath T hT f (t : ℝ) = f t by simp only [extendPath,projIcc_of_mem hT t.property]] at hg'
  apply hg'.congr_of_mem _ t.property
  intro r hr
  change u (projIcc 0 T hT r) = _
  rw [projIcc_of_mem hT hr]
  exact heq ⟨r,hr⟩

end EulerInjectivePathDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual smooth cylinder fields from continuous mixed-orbit paths

Uniform-time mixed L² regularity constructs a jointly continuous genuine
representative, smooth in all spatial/angular variables. A continuous L² time
right-hand side lifts through the injective Sobolev inclusion and yields the
actual pointwise within-time derivative, including both interval endpoints.
-/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderSobolevSpace EulerMetricTransport
  EulerVolterraConvolution EulerInjectivePathDerivative
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The genuine representative obtained by bounded H3 point evaluation. -/
def pointField (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p))
    (t : K) (x : LiftDomain period) : Space :=
  EulerSobolevPointEvaluation.pointEvaluation period x (sobolevPath period 3 p hp t)

/-- The reconstructed field is jointly continuous in time and cylinder position. -/
theorem pointField_joint_continuous (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p)) :
    Continuous (fun z : K × LiftDomain period => pointField period p hp z.1 z.2) :=
  EulerSobolevJointEvaluation.path_representative_joint_continuous period (sobolevPath period 3 p hp)

/-- The bounded point evaluation is exactly the smooth representative of each actual L² slice. -/
theorem pointField_eq_representative (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p)) (t : K) :
    pointField period p hp t = representative period (p t) (path_evaluation_smooth period p hp t) := by
  funext x
  apply EulerSobolevPointEvaluation.pointEvaluation_eq
  · exact smoothField_continuous period _ (representative_smooth period _ _)
  · simpa only [sobolevPath_value] using representative_ae period (p t) (path_evaluation_smooth period p hp t)

/-- Every time slice is genuinely smooth in all three spatial and the angular variable. -/
theorem pointField_smooth (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p))
    (t : K) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (pointField period p hp t) x) := by
  rw [pointField_eq_representative]
  exact representative_smooth period _ _ x

/-- The reconstructed field represents the original, rather than a separate chosen solution. -/
theorem pointField_ae (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p)) (t : K) :
    (p t : LiftDomain period → Space) =ᵐ[liftMeasure period] pointField period p hp t := by
  rw [pointField_eq_representative]
  exact representative_ae period _ _

section Derivative

variable (T : ℝ) (hT : 0 ≤ T) (p f : C(Icc (0 : ℝ) T,LiftL2 period))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a f))
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hd in
/-- The time equation is actual in each complete Sobolev space, by injectivity of its L² inclusion. -/
theorem sobolevPath_hasDerivWithinAt (q : ℕ) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (sobolevPath period q p hp))
      (sobolevPath period q f hf t) (Icc (0 : ℝ) T) t := by
  apply hasDerivWithinAt_of_injective_map (valueOperator period q) (value_injective period)
    T hT (sobolevPath period q p hp) (sobolevPath period q f hf)
  intro r hr
  have hdr := (hd ⟨r,hr.1.le,hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  convert hdr using 1
  · funext s
    exact sobolevPath_value period q p hp (projIcc 0 T hT s)
  · change value period (sobolevPath period q f hf (projIcc 0 T hT r)) = f ⟨r,hr.1.le,hr.2.le⟩
    rw [sobolevPath_value,projIcc_of_mem hT ⟨hr.1.le,hr.2.le⟩]

include hd in
/-- The pointwise PDE time derivative holds within the closed interval at every cylinder point. -/
theorem pointField_hasDerivWithinAt (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    HasDerivWithinAt (fun s => pointField period p hp (projIcc 0 T hT s) x)
      (pointField period f hf t x) (Icc (0 : ℝ) T) t := by
  have h := (EulerSobolevPointEvaluation.pointEvaluation period x).hasFDerivAt.comp_hasDerivWithinAt
    (t : ℝ) (sobolevPath_hasDerivWithinAt period T hT p f hp hf hd 3 t)
  exact h

end Derivative

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Exact classical mixed-word norms of the reconstructed cylinder field

The actual classical spatial/angular derivatives represent the exact L²
translation words. Consequently the fixed-Hq external-word sum equals the
block used by the inverse estimate, with no alphabet factor or radius loss.
-/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderSobolev EulerSpatialSobolevInverse
  EulerPressureSpatialRegularity EulerMetricTransport EulerStrongSmoothJet EulerParameterWordGevrey
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- The actual strong L² derivative for an ordered mixed word. -/
def strongWord (u : LiftL2 period) {n : ℕ} (w : Fin n → Fin 4) : LiftL2 period :=
  wordDerivative standardDirection (fun a : LiftTangent => translate period a u) w 0

@[simp] theorem strongWord_zero (u : LiftL2 period) (w : Fin 0 → Fin 4) : strongWord period u w = u := by
  simp only [strongWord,wordDerivative_zero,translate_zero]

/-- Appending a direction differentiates the actual field. -/
theorem strongWord_snoc (u : LiftL2 period) (hu : SmoothOrbit period u)
    {n : ℕ} (w : Fin n → Fin 4) (i : Fin 4) :
    strongWord period u (Fin.snoc w i) = strongWord period (orbitDerivative period u (standardDirection i)) w := by
  have he : directional standardDirection (fun a : LiftTangent => translate period a u) i =
      fun a : LiftTangent => translate period a (orbitDerivative period u (standardDirection i)) :=
    funext (fun a => (orbitDerivative_translation period u hu (standardDirection i) a).symm)
  unfold strongWord
  rw [wordDerivative_snoc standardDirection _ hu w i 0,he]

/-- A strong word is the actual mixed derivative at each translated label. -/
theorem strongWord_translation (u : LiftL2 period) (hu : SmoothOrbit period u)
    {n : ℕ} (w : Fin n → Fin 4) (a : LiftTangent) :
    translate period a (strongWord period u w) =
      wordDerivative standardDirection (fun b : LiftTangent => translate period b u) w a := by
  induction n generalizing u with
  | zero => simp only [strongWord_zero,wordDerivative_zero]
  | succ n ih =>
    have ho : strongWord period u w =
        strongWord period (orbitDerivative period u (standardDirection (w (Fin.last n)))) (Fin.init w) := by
      simpa only [Fin.snoc_init_self] using strongWord_snoc period u hu (Fin.init w) (w (Fin.last n))
    rw [ho,ih _ (orbitDerivative_smooth period u hu _) (Fin.init w)]
    have he : directional standardDirection (fun b : LiftTangent => translate period b u) (w (Fin.last n)) =
        fun b : LiftTangent => translate period b (orbitDerivative period u (standardDirection (w (Fin.last n)))) :=
      funext (fun b => (orbitDerivative_translation period u hu _ b).symm)
    simpa only [Fin.snoc_init_self,he] using
      (wordDerivative_snoc standardDirection (fun b : LiftTangent => translate period b u) hu
        (Fin.init w) (w (Fin.last n)) a).symm

/-- Every strong word has its genuine smooth full mixed orbit. -/
theorem strongWord_smooth (u : LiftL2 period) (hu : SmoothOrbit period u)
    {n : ℕ} (w : Fin n → Fin 4) : SmoothOrbit period (strongWord period u w) := by
  have he : (fun a : LiftTangent => translate period a (strongWord period u w)) =
      wordDerivative standardDirection (fun a : LiftTangent => translate period a u) w :=
    funext (strongWord_translation period u hu w)
  change ContDiff ℝ ∞ _
  rw [he]
  exact wordDerivative_contDiff standardDirection _ hu w

/-- The genuine strong word represents the literal classical cylinder derivative. -/
theorem strongWord_ae (u : LiftL2 period) (hu : SmoothOrbit period u)
    {n : ℕ} (w : Fin n → Fin 4) :
    (strongWord period u w : LiftDomain period → Space) =ᵐ[liftMeasure period]
      iteratedFieldDerivative period w (representative period u hu) := by
  have h := jet_word_ae period (le_refl n) u (spatialJet period n u hu) w
    (representative period u hu) (representative_ae period u hu) (representative_smooth period u hu)
  rw [spatialJet_word period n n (le_refl n)] at h
  exact h

/-- The reconstructed derivative representative equals the actual classical derivative pointwise. -/
theorem representative_strongWord (u : LiftL2 period) (hu : SmoothOrbit period u)
    {n : ℕ} (w : Fin n → Fin 4) :
    representative period (strongWord period u w) (strongWord_smooth period u hu w) =
      iteratedFieldDerivative period w (representative period u hu) := by
  apply Measure.eq_of_ae_eq
    ((representative_ae period _ (strongWord_smooth period u hu w)).symm.trans (strongWord_ae period u hu w))
  · exact smoothField_continuous period _ (representative_smooth period _ _)
  · exact smoothField_continuous period _
      (iteratedFieldDerivative_smooth period w _ (representative_smooth period u hu))

/-- Every actual classical mixed derivative lies in L²; this is proved from the solved orbit. -/
theorem classicalWord_memLp (u : LiftL2 period) (hu : SmoothOrbit period u)
    {n : ℕ} (w : Fin n → Fin 4) :
    MemLp (iteratedFieldDerivative period w (representative period u hu)) 2 (liftMeasure period) :=
  (Lp.memLp (strongWord period u w)).ae_eq (strongWord_ae period u hu w)

/-- The actual classical Hq norm is exactly the finite mixed-word base sum. -/
theorem classicalBaseSize_eq (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) :
    liftSobolevNorm period q (representative period u hu) =
      baseSize standardDirection q (fun a : LiftTangent => translate period a u) 0 := by
  rw [← jet_sobolevNorm_eq period u (spatialJet period q u hu) (representative period u hu)
    (representative_ae period u hu) (representative_smooth period u hu)]
  exact spatialJet_norm period q u hu

/-- The source's actual fixed-Hq external-word sum, on the literal classical field. -/
def classicalBlockSize (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin 4, liftSobolevNorm period q
    (iteratedFieldDerivative period w (representative period u hu))

/-- Exact norm identification, with no dimension factor and no radius enlargement. -/
theorem classicalBlockSize_eq (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) (n : ℕ) :
    classicalBlockSize period q u hu n =
      block standardDirection q (fun a : LiftTangent => translate period a u) n 0 := by
  unfold classicalBlockSize block
  apply sum_congr rfl
  intro w _
  rw [← representative_strongWord period u hu w,classicalBaseSize_eq]
  exact congrArg (fun g : LiftTangent → LiftL2 period => baseSize standardDirection q g 0)
    (funext (strongWord_translation period u hu w))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Time evaluation is a contraction, including for the full actual mixed-word Hq norm. -/
theorem path_classicalBlockSize_le (q : ℕ) (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a p))
    (t : K) (n : ℕ) :
    classicalBlockSize period q (p t) (path_evaluation_smooth period p hp t) n ≤
      block standardDirection q (fun a : LiftTangent => pathTranslate period a p) n 0 := by
  rw [classicalBlockSize_eq]
  have hn : ‖(ContinuousMap.evalCLM ℝ t : C(K,LiftL2 period) →L[ℝ] LiftL2 period)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro f
    simpa only [one_mul,ContinuousMap.evalCLM_apply] using f.norm_coe_le_norm t
  have h := block_comp_clm_le standardDirection q
    (ContinuousMap.evalCLM ℝ t : C(K,LiftL2 period) →L[ℝ] LiftL2 period)
    (fun a : LiftTangent => pathTranslate period a p) hp n 0
  exact h.trans ((mul_le_mul_of_nonneg_right hn
    (block_nonneg standardDirection q _ n 0)).trans_eq (one_mul _))

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Every actual classical spatial/angular word differentiates in time on the closed interval. -/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap EulerLiftedGradientSpace EulerMetricTransport
  EulerCylinderSobolevSpace EulerCylinderSobolev EulerSobolevWordBlocks
  EulerLpCylinderTranslation EulerVolterraConvolution
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem pointField_word_eq_evaluation (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (n : ℕ) (w : Fin n → Fin 4) (t : K) (x : LiftDomain P) :
    iteratedFieldDerivative P w (pointField P p hp t) x =
      EulerSobolevPointEvaluation.pointEvaluation P x
        (wordBlock P 3 n w (sobolevPath P (3+n) p hp t)) := by
  symm
  apply EulerSobolevPointEvaluation.pointEvaluation_eq
  · exact smoothField_continuous P _ (iteratedFieldDerivative_smooth P w _ (pointField_smooth P p hp t))
  · have he : value P (wordBlock P 3 n w (sobolevPath P (3+n) p hp t)) = strongWord P (p t) w := by
      rw [wordBlock_value]
      exact sobolev_coordinate P (3+n) (p t) (path_evaluation_smooth P p hp t)
        ⟨⟨n,by omega⟩,w⟩
    rw [he, pointField_eq_representative]
    exact strongWord_ae P (p t) (path_evaluation_smooth P p hp t) w

theorem pointField_word_joint_continuous (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (n : ℕ) (w : Fin n → Fin 4) :
    Continuous (fun z : K × LiftDomain P => iteratedFieldDerivative P w (pointField P p hp z.1) z.2) := by
  let v : C(K,SobolevSpace P 3) := (wordBlock P 3 n w).compLeftContinuous ℝ K (sobolevPath P (3+n) p hp)
  have h := EulerSobolevJointEvaluation.path_representative_joint_continuous P v
  change Continuous (fun z : K × LiftDomain P => EulerSobolevPointEvaluation.pointEvaluation P z.2
    (wordBlock P 3 n w (sobolevPath P (3+n) p hp z.1))) at h
  simpa only [pointField_word_eq_evaluation] using h

variable (T : ℝ) (hT : 0 ≤ T) (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hd in
/-- Time differentiation commutes with each actual spatial/angular word, including at endpoints. -/
theorem pointField_word_hasDerivWithinAt (n : ℕ) (w : Fin n → Fin 4)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    HasDerivWithinAt (fun r => iteratedFieldDerivative P w (pointField P p hp (projIcc 0 T hT r)) x)
      (iteratedFieldDerivative P w (pointField P f hf t) x) (Icc (0 : ℝ) T) t := by
  let L := (EulerSobolevPointEvaluation.pointEvaluation P x).comp (wordBlock P 3 n w)
  have h := L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
    (sobolevPath_hasDerivWithinAt P T hT p f hp hf hd (3+n) t)
  change HasDerivWithinAt
    (fun r => EulerSobolevPointEvaluation.pointEvaluation P x
      (wordBlock P 3 n w (sobolevPath P (3+n) p hp (projIcc 0 T hT r))))
    (EulerSobolevPointEvaluation.pointEvaluation P x (wordBlock P 3 n w (sobolevPath P (3+n) f hf t)))
    (Icc (0 : ℝ) T) t at h
  rw [← pointField_word_eq_evaluation P f hf n w t x] at h
  apply h.congr_of_mem _ t.property
  intro r _
  exact pointField_word_eq_evaluation P p hp n w (projIcc 0 T hT r) x

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual continuous L² paths for every ordered cylinder derivative. -/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerLiftedWeakDerivative EulerTransportDerivatives
  EulerCylinderSobolevSpace EulerCylinderSobolev EulerSobolevWordBlocks
  EulerLpCylinderTranslation EulerVolterraConvolution EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The actual uniform-time derivative word, evaluated at the untranslated path. -/
def wordPath (p : C(K,LiftL2 P)) {n : ℕ} (w : Fin n → Fin 4) : C(K,LiftL2 P) :=
  wordDerivative standardDirection (fun a : LiftTangent => pathTranslate P a p) w 0

variable (p : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

include hp in
theorem wordPath_apply {n : ℕ} (w : Fin n → Fin 4) (t : K) :
    wordPath P p w t = strongWord P (p t) w :=
  (path_word_evaluation P p hp w t).symm

include hp in
theorem wordPath_translation {n : ℕ} (w : Fin n → Fin 4) (a : LiftTangent) :
    pathTranslate P a (wordPath P p w) =
      wordDerivative standardDirection (fun b : LiftTangent => pathTranslate P b p) w a := by
  apply ContinuousMap.ext
  intro t
  rw [pathTranslate_apply, wordPath_apply P p hp,
    strongWord_translation P (p t) (path_evaluation_smooth P p hp t)]
  exact congrArg (fun D => D (fun j => standardDirection (w j)))
    ((ContinuousMap.evalCLM ℝ t : C(K,LiftL2 P) →L[ℝ] LiftL2 P).iteratedFDeriv_comp_left
      (hp.contDiffAt (x := a)) (i := n) ENat.LEInfty.out)

include hp in
theorem wordPath_orbit {n : ℕ} (w : Fin n → Fin 4) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (wordPath P p w)) := by
  simpa only [wordPath_translation P p hp] using
    wordDerivative_contDiff standardDirection (fun a : LiftTangent => pathTranslate P a p) hp w

theorem wordPath_ae {n : ℕ} (w : Fin n → Fin 4) (t : K) :
    (wordPath P p w t : LiftDomain P → Space) =ᵐ[liftMeasure P]
      iteratedFieldDerivative P w (pointField P p hp t) := by
  rw [wordPath_apply P p hp, pointField_eq_representative]
  exact strongWord_ae P (p t) (path_evaluation_smooth P p hp t) w

/-- The new path represents the literal derivative of the old classical field. -/
theorem pointField_wordPath {n : ℕ} (w : Fin n → Fin 4) (t : K) :
    pointField P (wordPath P p w) (wordPath_orbit P p hp w) t =
      iteratedFieldDerivative P w (pointField P p hp t) := by
  apply Measure.eq_of_ae_eq
    ((pointField_ae P (wordPath P p w) (wordPath_orbit P p hp w) t).symm.trans
      (wordPath_ae P p hp w t))
  · exact smoothField_continuous P _ (pointField_smooth P _ _ t)
  · exact smoothField_continuous P _
      (iteratedFieldDerivative_smooth P w _ (pointField_smooth P p hp t))

theorem wordPath_eq_sobolev (q : ℕ) {n : ℕ} (w : Fin n → Fin 4) (t : K) :
    value P (wordBlock P q n w (sobolevPath P (q+n) p hp t)) = wordPath P p w t := by
  rw [wordBlock_value, wordPath_apply P p hp]
  exact sobolev_coordinate P (q+n) (p t) (path_evaluation_smooth P p hp t)
    ⟨⟨n,by omega⟩,w⟩

/-- A single spatial or angular derivative retains an actual continuous-time L² path. -/
def derivativePath (i : Fin 4) : C(K,LiftL2 P) := wordPath P p (fun _ : Fin 1 => i)

include hp in
theorem derivativePath_translation (i : Fin 4) (a : LiftTangent) :
    pathTranslate P a (derivativePath P p i) =
      directional standardDirection (fun b : LiftTangent => pathTranslate P b p) i a := by
  rw [derivativePath, wordPath_translation P p hp]
  change iteratedFDeriv ℝ 1 (fun b : LiftTangent => pathTranslate P b p) a
    (fun _ : Fin 1 => standardDirection i) = _
  rw [iteratedFDeriv_one_apply]
  rfl

include hp in
theorem derivativePath_orbit (i : Fin 4) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (derivativePath P p i)) :=
  wordPath_orbit P p hp (fun _ : Fin 1 => i)

theorem pointField_derivativePath (i : Fin 4) (t : K) (x : LiftDomain P) :
    pointField P (derivativePath P p i) (derivativePath_orbit P p hp i) t x =
      fieldFDeriv P (pointField P p hp t) x (standardDirection i) :=
  congrFun (pointField_wordPath P p hp (fun _ : Fin 1 => i) t) x

include hp in
/-- Differentiation uses one external word, with no dimension-dependent radius loss. -/
theorem derivativePath_block_bound (i : Fin 4) (q n : ℕ) (a : LiftTangent) :
    block standardDirection q (fun b : LiftTangent => pathTranslate P b (derivativePath P p i)) n a ≤
      block standardDirection q (fun b : LiftTangent => pathTranslate P b p) (n+1) a := by
  have he : (fun b : LiftTangent => pathTranslate P b (derivativePath P p i)) =
      directional standardDirection (fun b : LiftTangent => pathTranslate P b p) i :=
    funext (derivativePath_translation P p hp i)
  rw [he, block_succ standardDirection q (fun b : LiftTangent => pathTranslate P b p) hp]
  exact Finset.single_le_sum
    (f := fun j : Fin 4 => block standardDirection q
      (directional standardDirection (fun b : LiftTangent => pathTranslate P b p) j) n a)
    (fun j _ => block_nonneg standardDirection q
      (directional standardDirection (fun b : LiftTangent => pathTranslate P b p) j) n a)
    (Finset.mem_univ i)

include hp in
theorem derivativePath_majorant (i : Fin 4) (q : ℕ) (R D : ℝ) (d : ℕ)
    (hb : ∀ n, block standardDirection q (fun a : LiftTangent => pathTranslate P a p) n 0 ≤
      D*majorant R d n) (n : ℕ) :
    block standardDirection q (fun a : LiftTangent => pathTranslate P a (derivativePath P p i)) n 0 ≤
      D*majorant R (d+1) n := by
  have h := (derivativePath_block_bound P p hp i q n 0).trans (hb (n+1))
  simpa only [majorant, show n+1+d=n+(d+1) by omega] using h

variable (T : ℝ) (hT : 0 ≤ T) (u f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hu : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a u))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT u) (f t) (Icc (0 : ℝ) T) t)

include hu hf hd in
/-- Every constructed derivative path has the derivative of the actual time equation. -/
theorem wordPath_hasDerivWithinAt {n : ℕ} (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (wordPath P u w))
      (wordPath P f w t) (Icc (0 : ℝ) T) t := by
  let L := (valueOperator P 0).comp (wordBlock P 0 n w)
  have h := L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
    (sobolevPath_hasDerivWithinAt P T hT u f hu hf hd (0+n) t)
  change HasDerivWithinAt
    (fun r => value P (wordBlock P 0 n w (sobolevPath P (0+n) u hu (projIcc 0 T hT r))))
    (value P (wordBlock P 0 n w (sobolevPath P (0+n) f hf t))) (Icc (0 : ℝ) T) t at h
  change HasDerivWithinAt (fun r => wordPath P u w (projIcc 0 T hT r))
    (wordPath P f w t) (Icc (0 : ℝ) T) t
  simpa only [wordPath_eq_sobolev] using h

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-!
A jointly measurable field which represents an actual Bochner L² family belongs
to the product L² space, with exactly the same norm.  This realizes nested
space/angle or time/space estimates without changing any derivative constants.
-/

noncomputable section

namespace EulerLpBochnerRealization

open MeasureTheory Filter
open scoped ENNReal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}

theorem norm_sq_eq_integral (u : Lp E 2 μ) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (Lp.memLp u)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _)]
  rw [inv_eq_one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

theorem fiber_integral (w : Lp (Lp E 2 ν) 2 μ) (f : α × β → E)
    (hrep : ∀ᵐ x ∂μ, (w x : β → E) =ᵐ[ν] fun y => f (x,y)) :
    (fun x => ∫ y, ‖f (x,y)‖^2 ∂ν) =ᵐ[μ] fun x => ‖w x‖^2 := by
  filter_upwards [hrep] with x hx
  rw [norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy]

variable [SFinite ν]

theorem field_memLp (w : Lp (Lp E 2 ν) 2 μ) (f : α × β → E)
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hrep : ∀ᵐ x ∂μ, (w x : β → E) =ᵐ[ν] fun y => f (x,y)) :
    MemLp f 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm hf).2
  apply (integrable_prod_iff (hf.norm.pow 2)).2
  constructor
  · filter_upwards [hrep] with x hx
    have hm : MemLp (fun y => f (x,y)) 2 ν := (memLp_congr_ae hx).1 (Lp.memLp (w x))
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  · have ho : Integrable (fun x => ‖w x‖^2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
    apply ho.congr
    filter_upwards [fiber_integral w f hrep] with x hx
    change ‖w x‖^2 = ∫ y, ‖‖f (x,y)‖^2‖ ∂ν
    simpa only [norm_pow, norm_norm] using hx.symm

/-- The genuine product-space representative of the given nested L² element. -/
def realization (w : Lp (Lp E 2 ν) 2 μ) (f : α × β → E)
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hrep : ∀ᵐ x ∂μ, (w x : β → E) =ᵐ[ν] fun y => f (x,y)) : Lp E 2 (μ.prod ν) :=
  (field_memLp w f hf hrep).toLp f

theorem realization_ae (w : Lp (Lp E 2 ν) 2 μ) (f : α × β → E)
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hrep : ∀ᵐ x ∂μ, (w x : β → E) =ᵐ[ν] fun y => f (x,y)) :
    (realization w f hf hrep : α × β → E) =ᵐ[μ.prod ν] f :=
  (field_memLp w f hf hrep).coeFn_toLp

variable [SFinite μ]

/-- Fubini preserves the exact L² norm, with no angle or dimension factor. -/
theorem realization_norm (w : Lp (Lp E 2 ν) 2 μ) (f : α × β → E)
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hrep : ∀ᵐ x ∂μ, (w x : β → E) =ᵐ[ν] fun y => f (x,y)) :
    ‖realization w f hf hrep‖ = ‖w‖ := by
  have he : ‖realization w f hf hrep‖^2 = ‖w‖^2 := by
    rw [norm_sq_eq_integral]
    calc
      _ = ∫ z, ‖f z‖^2 ∂μ.prod ν := by
        apply integral_congr_ae
        filter_upwards [realization_ae w f hf hrep] with z hz
        rw [hz]
      _ = ∫ x, ∫ y, ‖f (x,y)‖^2 ∂ν ∂μ :=
        integral_prod _ ((memLp_two_iff_integrable_sq_norm hf).1 (field_memLp w f hf hrep))
      _ = ∫ x, ‖w x‖^2 ∂μ := integral_congr_ae (fiber_integral w f hrep)
      _ = _ := (norm_sq_eq_integral w).symm
  nlinarith [norm_nonneg (realization w f hf hrep), norm_nonneg w]

end EulerLpBochnerRealization
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual spatial L² restrictions of smooth cylinder fields. The bound is
uniform over every continuous phase graph, including arbitrarily high
oscillation frequencies. -/

noncomputable section

namespace EulerCylinderGraphTrace

open Set MeasureTheory EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives EulerLpBochnerRealization
open scoped ContDiff Topology

variable (P : ℝ) [Fact (0 < P)]

private theorem norm_sq_of_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : Lp Vector3 2 μ) (f : X → Vector3)
    (hu : (u : X → Vector3) =ᵐ[μ] f) :
    ‖u‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [norm_sq_eq_integral]
  exact integral_congr_ae (hu.mono (fun _ hx =>
    congrArg (fun z : Vector3 => ‖z‖^2) hx))

variable (f : LiftDomain P → Vector3)
  (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x))
  (u v : LiftL2 P)
  (hu : (u : LiftDomain P → Vector3) =ᵐ[liftMeasure P] f)
  (hv : (v : LiftDomain P → Vector3) =ᵐ[liftMeasure P] fieldDerivative P (0,1) f)
  (θ : Vector3 → AddCircle P) (hθ : Continuous θ)

include hf hu hv hθ in
theorem graph_memLp_of_representatives :
    MemLp (fun x => f (x,θ x)) 2 volume :=
  (graph_memLp_and_energy_bound P f hf
    ((memLp_congr_ae hu).1 (Lp.memLp u))
    ((memLp_congr_ae hv).1 (Lp.memLp v)) θ hθ).1

/-- The actual L² class of the field on the prescribed phase graph. -/
def graphRealization : Lp Vector3 2 (volume : Measure Vector3) :=
  (graph_memLp_of_representatives P f hf u v hu hv θ hθ).toLp (fun x => f (x,θ x))

theorem graphRealization_ae :
    (graphRealization P f hf u v hu hv θ hθ : Vector3 → Vector3) =ᵐ[volume]
      fun x => f (x,θ x) :=
  (graph_memLp_of_representatives P f hf u v hu hv θ hθ).coeFn_toLp

include hf hu hv hθ in
/-- Any L² representative of this same graph satisfies the genuine trace bound. -/
theorem graph_norm_sq_le (w : Lp Vector3 2 (volume : Measure Vector3))
    (hw : (w : Vector3 → Vector3) =ᵐ[volume] fun x => f (x,θ x)) :
    ‖w‖^2 ≤ (2/P)*‖u‖^2+(2*P)*‖v‖^2 := by
  rw [norm_sq_of_ae volume w _ hw,
    norm_sq_of_ae (liftMeasure P) u f hu,
    norm_sq_of_ae (liftMeasure P) v _ hv]
  exact (graph_memLp_and_energy_bound P f hf
    ((memLp_congr_ae hu).1 (Lp.memLp u))
    ((memLp_congr_ae hv).1 (Lp.memLp v)) θ hθ).2

theorem graphRealization_norm_sq_le :
    ‖graphRealization P f hf u v hu hv θ hθ‖^2 ≤
      (2/P)*‖u‖^2+(2*P)*‖v‖^2 :=
  graph_norm_sq_le P f hf u v hu hv θ hθ _
    (graphRealization_ae P f hf u v hu hv θ hθ)

end EulerCylinderGraphTrace
end
end EulerChunkUnit

section EulerChunkUnit

/-! Restriction to a fixed continuous phase graph preserves time continuity
in actual spatial L². The proof uses the uniform trace estimate for differences. -/

noncomputable section

namespace EulerCylinderGraphTrace

open Set MeasureTheory Filter EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives
open scoped ContDiff Topology

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K]
  (u v : C(K,LiftL2 P)) (f : K → LiftDomain P → Vector3)
  (hf : ∀ t x, ContDiff ℝ ∞ (localFieldLift P (f t) x))
  (hu : ∀ t, (u t : LiftDomain P → Vector3) =ᵐ[liftMeasure P] f t)
  (hv : ∀ t, (v t : LiftDomain P → Vector3) =ᵐ[liftMeasure P]
    fieldDerivative P (0,1) (f t))
  (θ : Vector3 → AddCircle P) (hθ : Continuous θ)

def graphPathValue (t : K) : Lp Vector3 2 (volume : Measure Vector3) :=
  graphRealization P (f t) (hf t) (u t) (v t) (hu t) (hv t) θ hθ

theorem graphPathValue_ae (t : K) :
    (graphPathValue P u v f hf hu hv θ hθ t : Vector3 → Vector3) =ᵐ[volume]
      fun x => f t (x,θ x) :=
  graphRealization_ae P (f t) (hf t) (u t) (v t) (hu t) (hv t) θ hθ

theorem graphPathValue_sub_norm_sq_le (t s : K) :
    ‖graphPathValue P u v f hf hu hv θ hθ t-
      graphPathValue P u v f hf hu hv θ hθ s‖^2 ≤
      (2/P)*‖u t-u s‖^2+(2*P)*‖v t-v s‖^2 := by
  refine graph_norm_sq_le P (fun x => f t x-f s x)
    (fun x => (hf t x).sub (hf s x)) (u t-u s) (v t-v s) ?_ ?_ θ hθ _ ?_
  · filter_upwards [Lp.coeFn_sub (u t) (u s),hu t,hu s] with x hs ht hu
    exact hs.trans (congrArg₂ (·-·) ht hu)
  · filter_upwards [Lp.coeFn_sub (v t) (v s),hv t,hv s] with x hs ht hu
    exact hs.trans ((congrArg₂ (·-·) ht hu).trans
      (EulerMollifierUniform.fieldDerivative_sub P (0,1) (f t) (f s) (hf t) (hf s) x).symm)
  · filter_upwards [Lp.coeFn_sub
      (graphPathValue P u v f hf hu hv θ hθ t)
      (graphPathValue P u v f hf hu hv θ hθ s),
      graphPathValue_ae P u v f hf hu hv θ hθ t,
      graphPathValue_ae P u v f hf hu hv θ hθ s] with x hs ht hu
    exact hs.trans (congrArg₂ (·-·) ht hu)

theorem graphPathValue_continuous :
    Continuous (graphPathValue P u v f hf hu hv θ hθ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s => (2/P)*‖u s-u t‖^2+(2*P)*‖v s-v t‖^2)
      (𝓝 t) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero,add_zero] using
      ((((u.continuous.tendsto t).sub_const (u t)).norm.pow 2).const_mul (2/P)).add
        ((((v.continuous.tendsto t).sub_const (v t)).norm.pow 2).const_mul (2*P))
  have hsq := squeeze_zero
    (fun s => sq_nonneg ‖graphPathValue P u v f hf hu hv θ hθ s-
      graphPathValue P u v f hf hu hv θ hθ t‖)
    (fun s => graphPathValue_sub_norm_sq_le P u v f hf hu hv θ hθ s t) hlim
  have hr := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hr

/-- The continuous spatial L² path is constructed from the actual cylinder
path and its actual angular derivative. -/
def graphPath : C(K,Lp Vector3 2 (volume : Measure Vector3)) :=
  ⟨graphPathValue P u v f hf hu hv θ hθ,
    graphPathValue_continuous P u v f hf hu hv θ hθ⟩

end EulerCylinderGraphTrace
end
end EulerChunkUnit

section EulerChunkUnit

/-! Every smooth representative of a genuine all-order field tower has
continuous spatial L² restrictions, including all cylinder derivative words.
The graph estimate loses one angular derivative, with no frequency factor. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerStrongSmoothJet EulerMetricTransport
  EulerTransportDerivatives EulerCylinderGraphTrace
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : EulerAllOrderCorrectionData.FieldTower P T)

/-- The prescribed derivative coordinate is a genuine continuous L² path. -/
def derivativeWordPath (s n : ℕ) (w : Fin n → Fin 4) (hn : n ≤ s) :
    C(Icc (0 : ℝ) T,LiftL2 P) :=
  (wordOperator P (⟨⟨n,Nat.lt_succ_of_le hn⟩,w⟩ : SobolevWord s)).compLeftContinuous
    ℝ (Icc (0 : ℝ) T) (A.realization s)

variable (f : Icc (0 : ℝ) T → LiftDomain P → Vector3)
  (hf : ∀ t x, ContDiff ℝ ∞ (localFieldLift P (f t) x))
  (hrep : ∀ t, (A.field t : LiftDomain P → Vector3) =ᵐ[liftMeasure P] f t)

include hf hrep in
theorem derivativeWordPath_ae (s n : ℕ) (w : Fin n → Fin 4) (hn : n ≤ s)
    (t : Icc (0 : ℝ) T) :
    (A.derivativeWordPath s n w hn t : LiftDomain P → Vector3) =ᵐ[liftMeasure P]
      iteratedFieldDerivative P w (f t) := by
  have h := jet_word_ae P hn (value P (A.realization s t))
    (toJet P (A.realization s t)) w (f t)
    (by simpa only [A.value_eq] using hrep t) (hf t)
  rw [toJet_word P (A.realization s t) hn w] at h
  exact h

theorem derivativeWordPath_norm_le (s n : ℕ) (w : Fin n → Fin 4) (hn : n ≤ s)
    (t : Icc (0 : ℝ) T) :
    ‖A.derivativeWordPath s n w hn t‖ ≤ ‖A.realization s t‖ :=
  word_norm_le P (A.realization s t) (⟨⟨n,Nat.lt_succ_of_le hn⟩,w⟩ : SobolevWord s)

variable (θ : Vector3 → AddCircle P) (hθ : Continuous θ)

include hf hrep in
/-- The actual angular derivative used by the graph trace is another
coordinate of the same all-order tower. -/
theorem graphWord_angular_ae (n : ℕ) (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    (A.derivativeWordPath (n+1) (n+1) (Fin.cons 0 w) le_rfl t :
      LiftDomain P → Vector3) =ᵐ[liftMeasure P]
      fieldDerivative P (0,1) (iteratedFieldDerivative P w (f t)) := by
  simpa only [iteratedFieldDerivative_succ,Fin.cons_zero,Fin.tail_cons,
    standardDirection_zero] using
    A.derivativeWordPath_ae f hf hrep (n+1) (n+1) (Fin.cons 0 w) le_rfl t

/-- Graph restriction of an arbitrary actual cylinder derivative word,
constructed directly as a continuous spatial L² path. -/
def graphWordPath (n : ℕ) (w : Fin n → Fin 4) :
    C(Icc (0 : ℝ) T,Lp Vector3 2 (volume : Measure Vector3)) :=
  EulerCylinderGraphTrace.graphPath P
    (A.derivativeWordPath (n+1) n w (by omega))
    (A.derivativeWordPath (n+1) (n+1) (Fin.cons 0 w) le_rfl)
    (fun t => iteratedFieldDerivative P w (f t))
    (fun t => iteratedFieldDerivative_smooth P w (f t) (hf t))
    (A.derivativeWordPath_ae f hf hrep (n+1) n w (by omega))
    (A.graphWord_angular_ae f hf hrep n w) θ hθ

theorem graphWordPath_ae (n : ℕ) (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    (A.graphWordPath f hf hrep θ hθ n w t : Vector3 → Vector3) =ᵐ[volume]
      fun x => iteratedFieldDerivative P w (f t) (x,θ x) :=
  graphPathValue_ae P _ _ _ _ _ _ θ hθ t

theorem graphWordPath_norm_sq_le (n : ℕ) (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    ‖A.graphWordPath f hf hrep θ hθ n w t‖^2 ≤
      (2/P+2*P)*‖A.realization (n+1) t‖^2 := by
  have h := graph_norm_sq_le P
    (iteratedFieldDerivative P w (f t))
    (iteratedFieldDerivative_smooth P w (f t) (hf t))
    (A.derivativeWordPath (n+1) n w (by omega) t)
    (A.derivativeWordPath (n+1) (n+1) (Fin.cons 0 w) le_rfl t)
    (A.derivativeWordPath_ae f hf hrep (n+1) n w (by omega) t)
    (A.graphWord_angular_ae f hf hrep n w t) θ hθ _
    (A.graphWordPath_ae f hf hrep θ hθ n w t)
  have h0 := pow_le_pow_left₀ (norm_nonneg _)
    (A.derivativeWordPath_norm_le (n+1) n w (by omega) t) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (A.derivativeWordPath_norm_le (n+1) (n+1) (Fin.cons 0 w) le_rfl t) 2
  have hP : 0 < P := Fact.out
  calc
    _ ≤ _ := h
    _ ≤ (2/P)*‖A.realization (n+1) t‖^2+(2*P)*‖A.realization (n+1) t‖^2 :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = _ := by ring

end EulerAllOrderCorrectionData.FieldTower
end
end EulerChunkUnit

section EulerChunkUnit

/-! The graph trace estimate applies to the actual affine remainder in a
derivative quotient, with the same constants for all phase frequencies. -/

noncomputable section

namespace EulerCylinderGraphTrace

open Set MeasureTheory EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives
open scoped ContDiff

theorem affine_representative_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : Fin 3 → Lp Vector3 2 μ) (f : Fin 3 → X → Vector3)
    (hu : ∀ i, (u i : X → Vector3) =ᵐ[μ] f i) (a : ℝ) :
    ((a • (u 1-u 0)-u 2 : Lp Vector3 2 μ) : X → Vector3) =ᵐ[μ]
      fun x => a • (f 1 x-f 0 x)-f 2 x := by
  filter_upwards [Lp.coeFn_sub (a • (u 1-u 0)) (u 2),
    Lp.coeFn_smul a (u 1-u 0),Lp.coeFn_sub (u 1) (u 0),hu 0,hu 1,hu 2]
    with x h2 hs h1 h0 h1' h2'
  simp only [Pi.sub_apply,Pi.smul_apply,h2,hs,h1,h0,h1',h2']

variable (P : ℝ) [Fact (0 < P)]

omit [Fact (0 < P)] in
theorem affine_fieldDerivative (f : Fin 3 → LiftDomain P → Vector3)
    (hf : ∀ i x, ContDiff ℝ ∞ (localFieldLift P (f i) x))
    (a : ℝ) (z : LiftDomain P) :
    fieldDerivative P (0,1) (fun x => a • (f 1 x-f 0 x)-f 2 x) z =
      a • (fieldDerivative P (0,1) (f 1) z-fieldDerivative P (0,1) (f 0) z)-
        fieldDerivative P (0,1) (f 2) z := by
  have h := (((((hf 1 z).differentiable (by simp)) 0).hasFDerivAt.sub
    ((((hf 0 z).differentiable (by simp)) 0).hasFDerivAt)).const_smul a).sub
    ((((hf 2 z).differentiable (by simp)) 0).hasFDerivAt)
  exact congrArg (fun L : LiftTangent →L[ℝ] Vector3 => L (0,1)) h.fderiv

theorem graph_affine_norm_sq_le
    (f : Fin 3 → LiftDomain P → Vector3)
    (hf : ∀ i x, ContDiff ℝ ∞ (localFieldLift P (f i) x))
    (u v : Fin 3 → LiftL2 P)
    (hu : ∀ i, (u i : LiftDomain P → Vector3) =ᵐ[liftMeasure P] f i)
    (hv : ∀ i, (v i : LiftDomain P → Vector3) =ᵐ[liftMeasure P]
      fieldDerivative P (0,1) (f i))
    (θ : Vector3 → AddCircle P) (hθ : Continuous θ)
    (w : Fin 3 → Lp Vector3 2 (volume : Measure Vector3))
    (hw : ∀ i, (w i : Vector3 → Vector3) =ᵐ[volume] fun x => f i (x,θ x))
    (a : ℝ) :
    ‖a • (w 1-w 0)-w 2‖^2 ≤
      (2/P)*‖a • (u 1-u 0)-u 2‖^2+(2*P)*‖a • (v 1-v 0)-v 2‖^2 := by
  refine graph_norm_sq_le P (fun x => a • (f 1 x-f 0 x)-f 2 x)
    (fun x => (((hf 1 x).sub (hf 0 x)).const_smul a).sub (hf 2 x))
    (a • (u 1-u 0)-u 2) (a • (v 1-v 0)-v 2)
    (affine_representative_ae (liftMeasure P) u f hu a) ?_ θ hθ _
    (affine_representative_ae volume w (fun i x => f i (x,θ x)) hw a)
  filter_upwards [affine_representative_ae (liftMeasure P) v
    (fun i => fieldDerivative P (0,1) (f i)) hv a] with x hx
  exact hx.trans (affine_fieldDerivative P f hf a x).symm

end EulerCylinderGraphTrace
end
end EulerChunkUnit


