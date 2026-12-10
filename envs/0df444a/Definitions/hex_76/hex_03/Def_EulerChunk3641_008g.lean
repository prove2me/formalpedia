-- Prove2me | Definitions.hex_76.hex_03.Def_EulerChunk3641_008g
-- name    : EulerChunk3641_008g
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T07:09:58.142839+00:00
-- url     : https://prove2.me/theorems/76037515-58e9-5cfd-899a-29c50a0f604a
-- title:
--   Euler blowup chunk 008g (#3641)
-- statement:
--   Chunk 008g of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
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
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
import Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
import Definitions.hex_be.hex_b0.Def_EulerChunk3641_008b
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
section EulerChunkUnit

/-! Finite algebra on actual cylinder-path witnesses of raw packet fields. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerMetricTransport EulerPacketProfileRecursion
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}

/-- Recover a raw witness from an actual continuous representative of its L² path. -/
def ofLifted (p : C(Icc (0 : ℝ) T,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (f : Icc (0 : ℝ) T → LiftDomain P → Space) (hc : ∀ t, Continuous (f t))
    (hrep : ∀ t, (p t : LiftDomain P → Space) =ᵐ[liftMeasure P] f t)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = f t (x,(θ : AddCircle P))) :
    Field P T raw where
  path := p
  orbit := hp
  raw_eq t x θ := (he t x θ).trans (congrFun
    (Measure.eq_of_ae_eq ((hrep t).symm.trans (pointField_ae P p hp t))
      (hc t) (smoothField_continuous P _ (pointField_smooth P p hp t))) (x,(θ : AddCircle P)))

/-- Equality is needed only on the actual closed time interval. -/
def congr (G : Field P T raw)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw' (t,(x,θ)) = raw (t,(x,θ))) :
    Field P T raw' where
  path := G.path
  orbit := G.orbit
  raw_eq t x θ := (he t x θ).trans (G.raw_eq t x θ)

def zero (P T : ℝ) [Fact (0 < P)] : Field P T (0 : VectorField) :=
  ofLifted 0 (by simpa only [map_zero] using (contDiff_const :
      ContDiff ℝ ∞ (fun _ : LiftTangent => (0 : C(Icc (0 : ℝ) T,LiftL2 P)))))
    (fun _ _ => 0) (fun _ => continuous_const)
    (fun _ => Lp.coeFn_zero Space 2 (liftMeasure P)) (fun _ _ _ => rfl)

def add (G : Field P T raw) (H : Field P T raw') : Field P T (raw+raw') :=
  ofLifted (G.path+H.path) (by simpa only [map_add] using G.orbit.add H.orbit)
    (fun t x => pointField P G.path G.orbit t x+pointField P H.path H.orbit t x)
    (fun t => (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)).add
      (smoothField_continuous P _ (pointField_smooth P H.path H.orbit t)))
    (fun t => by
      filter_upwards [Lp.coeFn_add (G.path t) (H.path t),pointField_ae P G.path G.orbit t,
        pointField_ae P H.path H.orbit t] with x ha hg hh
      exact ha.trans (congrArg₂ (·+·) hg hh))
    (fun t x θ => by simp only [Pi.add_apply,G.raw_eq,H.raw_eq])

def neg (G : Field P T raw) : Field P T (-raw) :=
  ofLifted (-G.path) (by simpa only [map_neg] using G.orbit.neg)
    (fun t x => -pointField P G.path G.orbit t x)
    (fun t => (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)).neg)
    (fun t => by
      filter_upwards [Lp.coeFn_neg (G.path t),pointField_ae P G.path G.orbit t] with x hn hg
      exact hn.trans (congrArg Neg.neg hg))
    (fun t x θ => by simp only [Pi.neg_apply,G.raw_eq])

def sub (G : Field P T raw) (H : Field P T raw') : Field P T (raw-raw') :=
  (G.add H.neg).congr (fun t x θ => by simp only [sub_eq_add_neg])

def smul (G : Field P T raw) (c : ℝ) : Field P T (c • raw) :=
  ofLifted (c • G.path) (by simpa only [map_smul] using G.orbit.const_smul c)
    (fun t x => c • pointField P G.path G.orbit t x)
    (fun t => (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)).const_smul c)
    (fun t => by
      filter_upwards [Lp.coeFn_smul c (G.path t),pointField_ae P G.path G.orbit t] with x hs hg
      exact hs.trans (congrArg (c • ·) hg))
    (fun t x θ => by simp only [Pi.smul_apply,G.raw_eq])

/-- Literal finite raw sums have a single actual continuous L² witness. -/
def finsetSum {ι : Type*} (s : Finset ι) (f : ι → VectorField)
    (G : ∀ i, Field P T (f i)) : Field P T (∑ i ∈ s, f i) :=
  ofLifted (∑ i ∈ s, (G i).path)
    (by simpa only [map_sum] using ContDiff.sum (fun i _ => (G i).orbit))
    (fun t x => ∑ i ∈ s, pointField P (G i).path (G i).orbit t x)
    (fun t => continuous_finsetSum s (fun i _ =>
      smoothField_continuous P _ (pointField_smooth P (G i).path (G i).orbit t)))
    (fun t => by
      have he : (∑ i ∈ s, (G i).path) t = ∑ i ∈ s, (G i).path t :=
        map_sum (ContinuousMap.evalCLM ℝ t) (fun i => (G i).path) s
      have hall : ∀ᵐ x ∂liftMeasure P, ∀ i ∈ s,
          (G i).path t x = pointField P (G i).path (G i).orbit t x :=
        (Filter.eventually_all_finset s).mpr (fun i _ => pointField_ae P (G i).path (G i).orbit t)
      filter_upwards [Lp.coeFn_fun_finsetSum s (fun i => (G i).path t),hall] with x hs hg
      exact (congrArg (fun u : LiftL2 P => u x) he).trans
        (hs.trans (sum_congr rfl (fun i hi => hg i hi))))
    (fun t x θ => by
      rw [Finset.sum_apply]
      exact sum_congr rfl (fun i _ => (G i).raw_eq t x θ))

@[simp] theorem add_path (G : Field P T raw) (H : Field P T raw') :
    (G.add H).path = G.path+H.path := rfl

@[simp] theorem neg_path (G : Field P T raw) : (G.neg).path = -G.path := rfl

@[simp] theorem smul_path (G : Field P T raw) (c : ℝ) : (G.smul c).path = c • G.path := rfl

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Every closed subspace of a finite product of Hilbert spaces has a bounded
retraction. We use the equivalent Hilbert product norm only to construct the
retraction; all stated spaces retain their original sup norms.
-/

noncomputable section

namespace EulerHilbertProductSubspace

open ContinuousLinearMap

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

def hilbertEquiv : (ι → E) ≃L[ℝ] PiLp 2 (fun _ : ι => E) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => E)).symm

def hilbertSubspace (S : ClosedSubmodule ℝ (ι → E)) :
    ClosedSubmodule ℝ (PiLp 2 (fun _ : ι => E)) := S.mapEquiv hilbertEquiv

def restriction (S : ClosedSubmodule ℝ (ι → E)) : hilbertSubspace S →L[ℝ] S :=
  (hilbertEquiv.symm.toContinuousLinearMap.comp (hilbertSubspace S).toSubmodule.subtypeL).codRestrict
    S.toSubmodule (fun u => (ClosedSubmodule.mem_mapEquiv_iff hilbertEquiv S u).mp u.property)

/-- A genuine bounded retraction, obtained from orthogonal projection in the equivalent Hilbert norm. -/
def retraction (S : ClosedSubmodule ℝ (ι → E)) : (ι → E) →L[ℝ] S :=
  (restriction S).comp ((hilbertSubspace S).toSubmodule.orthogonalProjectionOnto.comp
    hilbertEquiv.toContinuousLinearMap)

@[simp] theorem retraction_subtype (S : ClosedSubmodule ℝ (ι → E)) (u : S) :
    retraction S (u : ι → E) = u := by
  have hu : hilbertEquiv (u : ι → E) ∈ hilbertSubspace S :=
    (ClosedSubmodule.mem_mapEquiv_iff' hilbertEquiv S (u : ι → E)).mpr u.property
  have hp := (hilbertSubspace S).toSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (⟨hilbertEquiv (u : ι → E),hu⟩ : hilbertSubspace S)
  apply Subtype.ext
  change hilbertEquiv.symm
    (((hilbertSubspace S).toSubmodule.orthogonalProjectionOnto (hilbertEquiv (u : ι → E))) :
      PiLp 2 (fun _ : ι => E)) = (u : ι → E)
  rw [hp]
  exact hilbertEquiv.symm_apply_apply (u : ι → E)

section Paths

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Interchange a finite tuple and a continuous path by a bounded linear map. -/
def packPaths : (ι → C(K,V)) →L[ℝ] C(K,ι → V) := by
  classical
  exact ∑ i : ι, ((ContinuousLinearMap.single ℝ (fun _ : ι => V) i).compLeftContinuous ℝ K).comp
    (ContinuousLinearMap.proj i)

omit [CompactSpace K] in
@[simp] theorem packPaths_apply (p : ι → C(K,V)) (t : K) (i : ι) :
    packPaths (ι := ι) (K := K) (V := V) p t i = p i t := by
  classical
  simp [packPaths, sum_apply]
  change (∑ j : ι, Pi.single j (p j t) i) = p i t
  simp [Pi.single_apply]

end Paths
end EulerHilbertProductSubspace
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Smoothness of the actual translated continuous Sobolev path

The finite Sobolev array consists of genuine derivative words of the given
L² orbit. A bounded retraction of the closed compatible-array space proves
its smoothness in the complete Hq path norm. It is used qualitatively only.
-/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolevSpace EulerLpCylinderTranslation EulerParameterWordGevrey
  EulerHilbertProductSubspace EulerCylinderSobolev
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]

def sobolevPathTranslate (q : ℕ) (a : LiftTangent) :
    C(K,SobolevSpace P q) →L[ℝ] C(K,SobolevSpace P q) :=
  (sobolevTranslation P q (coveringMap P a)).compLeftContinuous ℝ K

def sobolevOrbit (q : ℕ) (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) (a : LiftTangent) :
    C(K,SobolevSpace P q) := sobolevPathTranslate P q a (sobolevPath P q p hp)

@[simp] theorem sobolevOrbit_value (q : ℕ) (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (a : LiftTangent) (t : K) : value P (sobolevOrbit P q p hp a t) = pathTranslate P a p t := by
  change translation P (coveringMap P a) (value P (sobolevPath P q p hp t)) = _
  rw [sobolevPath_value]
  rfl

theorem sobolevOrbit_coordinate (q : ℕ) (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (a : LiftTangent) (t : K) (w : SobolevWord q) :
    (sobolevOrbit P q p hp a t).val w =
      wordDerivative standardDirection (fun b : LiftTangent => pathTranslate P b p) w.2 a t := by
  have hc : (sobolevPath P q p hp t).val w = wordPath P p w.2 t := by
    exact (sobolev_coordinate P q (p t) (path_evaluation_smooth P p hp t) w).trans
      (path_word_evaluation P p hp w.2 t)
  change translate P a ((sobolevPath P q p hp t).val w) = _
  rw [hc]
  exact congrArg (fun z : C(K,LiftL2 P) => z t) (wordPath_translation P p hp w.2 a)

def assembleSobolevPath (q : ℕ) :
    (SobolevWord q → C(K,LiftL2 P)) →L[ℝ] C(K,SobolevSpace P q) :=
  ((retraction (sobolevSubspace P q)).compLeftContinuous ℝ K).comp packPaths

theorem sobolevOrbit_eq_assemble (q : ℕ) (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) (a : LiftTangent) :
    sobolevOrbit P q p hp a = assembleSobolevPath P q
      (fun w => wordDerivative standardDirection (fun b : LiftTangent => pathTranslate P b p) w.2 a) := by
  apply ContinuousMap.ext
  intro t
  have he : packPaths (fun w : SobolevWord q =>
        wordDerivative standardDirection (fun b : LiftTangent => pathTranslate P b p) w.2 a) t =
      (sobolevOrbit P q p hp a t).val := by
    funext w
    rw [packPaths_apply]
    exact (sobolevOrbit_coordinate P q p hp a t w).symm
  change sobolevOrbit P q p hp a t = retraction (sobolevSubspace P q) _
  exact ((congrArg (retraction (sobolevSubspace P q)) he).trans
    (retraction_subtype (sobolevSubspace P q) (sobolevOrbit P q p hp a t))).symm

/-- Actual L² orbit smoothness promotes to every fixed complete Sobolev path space. -/
theorem sobolevOrbit_contDiff (q : ℕ) (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) :
    ContDiff ℝ ∞ (sobolevOrbit P q p hp) := by
  have he : sobolevOrbit P q p hp = fun a => assembleSobolevPath P q
      (fun w => wordDerivative standardDirection (fun b : LiftTangent => pathTranslate P b p) w.2 a) :=
    funext (sobolevOrbit_eq_assemble P q p hp)
  rw [he]
  apply (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := SobolevWord q → C(K,LiftL2 P)) (F := C(K,SobolevSpace P q)) (assembleSobolevPath P q)).comp
  apply contDiff_pi.mpr
  intro w
  exact wordDerivative_contDiff standardDirection (fun b : LiftTangent => pathTranslate P b p) hp w.2

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Bounded operators on continuous time paths

The multiplier and initial integral are actual continuous linear maps. The
primitive has the prescribed derivative, including the one-sided endpoint
statements, and the uniform bound is exactly the interval length.
-/

noncomputable section


namespace EulerContinuousTimeIntegral

open Set ContinuousLinearMap EulerVolterraConvolution
open scoped Topology Interval

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise multiplication by an operator-valued continuous path. -/
def multiplierLinear (A : C(K,E →L[ℝ] F)) : C(K,E) →ₗ[ℝ] C(K,F) where
  toFun f := ⟨fun t => A t (f t), A.continuous.clm_apply f.continuous⟩
  map_add' f g := by ext t; exact map_add (A t) (f t) (g t)
  map_smul' r f := by ext t; exact map_smul (A t) r (f t)

/-- The multiplier has the literal coefficient bound. -/
theorem multiplierLinear_bound (A : C(K,E →L[ℝ] F)) (f : C(K,E)) :
    ‖multiplierLinear A f‖ ≤ ‖A‖ * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg f))).2
  intro t
  exact ((A t).le_opNorm (f t)).trans
    (mul_le_mul (A.norm_coe_le_norm t) (f.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg A))

/-- The genuine bounded multiplier on continuous time paths. -/
def multiplier (A : C(K,E →L[ℝ] F)) : C(K,E) →L[ℝ] C(K,F) :=
  (multiplierLinear A).mkContinuous ‖A‖ (multiplierLinear_bound A)

@[simp] theorem multiplier_apply (A : C(K,E →L[ℝ] F)) (f : C(K,E)) (t : K) :
    multiplier A f t = A t (f t) := rfl

/-- No derivative-dependent loss enters continuous path multiplication. -/
theorem multiplier_norm (A : C(K,E →L[ℝ] F)) : ‖multiplier A‖ ≤ ‖A‖ :=
  (multiplierLinear A).mkContinuous_norm_le (norm_nonneg A) (multiplierLinear_bound A)

section Primitive

variable [CompleteSpace E] (T : ℝ) (hT : 0 ≤ T)

/-- The literal zero-initial-time integral. -/
def realIntegral (f : C(Icc (0 : ℝ) T,E)) : ℝ → E :=
  fun t => ∫ s in (0 : ℝ)..t, extendPath T hT f s

/-- The integral has the actual classical derivative. -/
theorem realIntegral_hasDerivAt (f : C(Icc (0 : ℝ) T,E)) (t : ℝ) :
    HasDerivAt (realIntegral T hT f) (extendPath T hT f t) t := by
  have hc := extendPath_continuous T hT f
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The actual integral is a continuous time path. -/
def integralLinear : C(Icc (0 : ℝ) T,E) →ₗ[ℝ] C(Icc (0 : ℝ) T,E) where
  toFun f := ⟨fun t => realIntegral T hT f t,
    ((show Differentiable ℝ (realIntegral T hT f) from fun t =>
      (realIntegral_hasDerivAt T hT f t).differentiableAt).continuous).comp continuous_subtype_val⟩
  map_add' f g := by
    ext t
    exact intervalIntegral.integral_add ((extendPath_continuous T hT f).intervalIntegrable 0 t)
      ((extendPath_continuous T hT g).intervalIntegrable 0 t)
  map_smul' r f := by
    ext t
    exact intervalIntegral.integral_smul r (extendPath T hT f)

/-- The uniform norm of the primitive is bounded by time length times the input norm. -/
theorem integralLinear_bound (f : C(Icc (0 : ℝ) T,E)) :
    ‖integralLinear T hT f‖ ≤ T*‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg f))).2
  intro t
  have hp : ‖realIntegral T hT f t‖ ≤ ‖f‖ * (t : ℝ) := by
    simpa only [realIntegral, extendPath, sub_zero, abs_of_nonneg t.property.1] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s (_ : s ∈ Ι (0 : ℝ) (t : ℝ)) => f.norm_coe_le_norm (projIcc 0 T hT s)))
  exact hp.trans (by nlinarith [t.property.2, norm_nonneg f])

/-- The zero-initial-time integral as a bounded linear operator. -/
def integral : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  (integralLinear T hT).mkContinuous T (integralLinear_bound T hT)

@[simp] theorem integral_apply (f : C(Icc (0 : ℝ) T,E)) (t : Icc (0 : ℝ) T) :
    integral T hT f t = realIntegral T hT f t := rfl

/-- The exact operator bound for the initial primitive. -/
theorem integral_norm : ‖integral (E := E) T hT‖ ≤ T := by
  apply opNorm_le_bound _ hT
  intro f
  exact integralLinear_bound T hT f

@[simp] theorem integral_initial (f : C(Icc (0 : ℝ) T,E)) :
    integral T hT f ⟨0,le_rfl,hT⟩ = 0 := by
  exact intervalIntegral.integral_same

/-- The primitive has the prescribed within-interval derivative at every time. -/
theorem integral_hasDerivWithinAt (f : C(Icc (0 : ℝ) T,E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (integral T hT f)) (f t) (Icc (0 : ℝ) T) t := by
  have hd : HasDerivWithinAt (realIntegral T hT f) (f t) (Icc (0 : ℝ) T) t := by
    simpa only [extendPath, projIcc_of_mem hT t.property] using
      (realIntegral_hasDerivAt T hT f t).hasDerivWithinAt (s := Icc (0 : ℝ) T)
  apply hd.congr_of_mem _ t.property
  intro s hs
  simp only [extendPath, projIcc_of_mem hT hs, integral_apply]

/-- A path with this derivative is its initial value plus the actual integral. -/
theorem eq_initial_add_integral (f : C(Icc (0 : ℝ) T,E)) (a : ℝ → E)
    (ha : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt a (f t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) : a t = a 0 + integral T hT f t := by
  have hd : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r => a r - realIntegral T hT f r) 0 (Icc (0 : ℝ) T) s := by
    intro s hs
    have hp := (ha ⟨s,hs⟩).sub (realIntegral_hasDerivAt T hT f s).hasDerivWithinAt
    change HasDerivWithinAt (a - realIntegral T hT f) 0 (Icc (0 : ℝ) T) s
    simpa only [extendPath, projIcc_of_mem hT hs, sub_self] using hp
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun s hs => by simp) (convex_Icc (0 : ℝ) T)
    (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) t.property
  have he : a t - realIntegral T hT f t = a 0 := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, realIntegral,
      intervalIntegral.integral_same, sub_zero] using hb
  exact sub_eq_iff_eq_add.mp he

end Primitive

end EulerContinuousTimeIntegral
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine coefficient calculus on continuous path spaces

Pointwise multiplication by an operator-valued continuous path depends
bounded-linearly on that path. Its operator norm, actual parameter
derivatives, and factorial estimates therefore come directly from the
coefficient, with no loss in the coefficient amplitude.
-/

noncomputable section

namespace EulerContinuousPathCalculus

open ContinuousLinearMap EulerContinuousTimeIntegral EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K,E) := inferInstance
private local instance : NormedSpace ℝ C(K,E) := inferInstance
private local instance : NormedAddCommGroup C(K,F) := inferInstance
private local instance : NormedSpace ℝ C(K,F) := inferInstance
private local instance : NormedAddCommGroup C(K,E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K,E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (C(K,E) →L[ℝ] C(K,F)) := inferInstance
private local instance : NormedSpace ℝ (C(K,E) →L[ℝ] C(K,F)) := inferInstance

/-- The actual coefficient-to-continuous-multiplier map is linear. -/
def coefficientLinear : C(K,E →L[ℝ] F) →ₗ[ℝ] (C(K,E) →L[ℝ] C(K,F)) where
  toFun := multiplier
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro p
    apply ContinuousMap.ext
    intro t
    rfl
  map_smul' r A := by
    apply ContinuousLinearMap.ext
    intro p
    apply ContinuousMap.ext
    intro t
    rfl

/-- A bounded linear map in the actual uniform coefficient norm. -/
def coefficientMap : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) where
  toLinearMap := coefficientLinear
  cont := AddMonoidHomClass.continuous_of_bound (coefficientLinear (K := K) (E := E) (F := F))
    1 (fun A => by
      change ‖multiplier A‖ ≤ (1 : ℝ)*‖A‖
      simpa only [one_mul] using multiplier_norm A)

@[simp] theorem coefficientMap_apply (A : C(K,E →L[ℝ] F)) : coefficientMap A = multiplier A := rfl

/-- Coefficient lifting to continuous paths is a norm contraction. -/
theorem coefficientMap_norm : ‖coefficientMap (K := K) (E := E) (F := F)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  simpa only [coefficientMap_apply, one_mul] using multiplier_norm A

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Genuine parameter regularity of the continuous multiplier. -/
theorem contDiff_multiplier (A : P → C(K,E →L[ℝ] F)) {n : ℕ∞ω} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x => multiplier (A x)) := by
  change ContDiff ℝ n ((coefficientMap (K := K) (E := E) (F := F)) ∘ A)
  exact ContDiff.comp (g := coefficientMap (K := K) (E := E) (F := F)) (f := A)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(K,E →L[ℝ] F)) (F := C(K,E) →L[ℝ] C(K,F)) coefficientMap) hA

/-- Actual derivative estimates of the continuous multiplier have no amplitude loss. -/
theorem multiplier_bound (A : P → C(K,E →L[ℝ] F)) (hA : ContDiff ℝ ∞ A)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C*majorant R d n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => multiplier (A y)) x‖ ≤ C*majorant R d n :=
  contraction_bound (coefficientMap (K := K) (E := E) (F := F)) coefficientMap_norm
    A hA R C hR hC d hb n x

/-- Pointwise application to a continuous path is genuinely smooth. -/
theorem contDiff_apply (A : P → C(K,E →L[ℝ] F)) (f : P → C(K,E))
    {n : ℕ∞ω} (hA : ContDiff ℝ n A) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => multiplier (A x) (f x)) :=
  (contDiff_multiplier A hA).clm_apply hf

/-- The actual pointwise product obeys the fixed factorial product estimate. -/
theorem apply_bound (A : P → C(K,E →L[ℝ] F)) (f : P → C(K,E))
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (c d : ℕ)
    (hA_bound : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C*majorant R c n)
    (hf_bound : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => multiplier (A y) (f y)) x‖ ≤
      (3*C*D)*majorant R (c+d) n :=
  clm_apply_bound (fun y => multiplier (A y)) f (contDiff_multiplier A hA) hf
    R C D hR hC hD c d (multiplier_bound A hA R C hR hC c hA_bound) hf_bound n x

end EulerContinuousPathCalculus
end
end EulerChunkUnit


