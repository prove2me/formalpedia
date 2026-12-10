-- Prove2me | Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
-- name    : EulerChunk3641_008
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T04:36:59.563403+00:00
-- url     : https://prove2.me/theorems/6f468640-9649-5df6-af1c-50403dd22b60
-- title:
--   Euler blowup chunk 008 (#3641)
-- statement:
--   Chunk 008 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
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

section EulerChunkUnit

/-! Currying an actual L² field of derivatives into a bounded derivative operator. -/

noncomputable section

namespace EulerLpDerivative

open MeasureTheory

variable {X P V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure X)

def applyDerivative (D : Lp (P →L[ℝ] V) 2 μ) (a : P) : Lp V 2 μ :=
  (ContinuousLinearMap.apply ℝ V a).compLpL 2 μ D

theorem applyDerivative_ae (D : Lp (P →L[ℝ] V) 2 μ) (a : P) :
    applyDerivative μ D a =ᵐ[μ] fun x => D x a :=
  (ContinuousLinearMap.apply ℝ V a).coeFn_compLp D

theorem applyDerivative_norm_le (D : Lp (P →L[ℝ] V) 2 μ) (a : P) :
    ‖applyDerivative μ D a‖ ≤ ‖D‖ * ‖a‖ := by
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [applyDerivative_ae μ D a] with x hx
  rw [hx, mul_comm]
  exact (D x).le_opNorm a

def derivativeLinear (D : Lp (P →L[ℝ] V) 2 μ) : P →ₗ[ℝ] Lp V 2 μ where
  toFun := applyDerivative μ D
  map_add' a b := by
    apply Lp.ext
    filter_upwards [applyDerivative_ae μ D (a+b), applyDerivative_ae μ D a,
      applyDerivative_ae μ D b, Lp.coeFn_add (applyDerivative μ D a) (applyDerivative μ D b)]
      with x hab ha hb hs
    rw [hab, hs]
    simp only [Pi.add_apply]
    rw [ha, hb, map_add]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [applyDerivative_ae μ D (c • a), applyDerivative_ae μ D a,
      Lp.coeFn_smul c (applyDerivative μ D a)] with x hca ha hs
    change (applyDerivative μ D (c • a)) x = (c • applyDerivative μ D a) x
    rw [hca, hs]
    simp only [Pi.smul_apply]
    rw [ha, map_smul]

/-- This is a concrete bounded derivative with values in the actual L² function space. -/
def derivativeMap (D : Lp (P →L[ℝ] V) 2 μ) : P →L[ℝ] Lp V 2 μ :=
  (derivativeLinear μ D).mkContinuous ‖D‖ (applyDerivative_norm_le μ D)

theorem derivativeMap_ae (D : Lp (P →L[ℝ] V) 2 μ) (a : P) :
    derivativeMap μ D a =ᵐ[μ] fun x => D x a := applyDerivative_ae μ D a

theorem derivativeMap_norm_le (D : Lp (P →L[ℝ] V) 2 μ) : ‖derivativeMap μ D‖ ≤ ‖D‖ :=
  (derivativeMap μ D).opNorm_le_bound (norm_nonneg D) (applyDerivative_norm_le μ D)

end EulerLpDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-! Closed differentiability for strongly continuous linear isometric actions. -/

noncomputable section

namespace EulerIsometricAction

open Filter
open scoped Topology

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasFDerivAt_all (τ : P → E →ₗᵢ[ℝ] E)
    (hadd : ∀ a b u, τ a (τ b u) = τ (a+b) u)
    (u : E) (D : P →L[ℝ] E) (h : HasFDerivAt (fun a => τ a u) D 0) (a : P) :
    HasFDerivAt (fun b => τ b u) ((τ a).toContinuousLinearMap.comp D) a := by
  have hs := (τ a).toContinuousLinearMap.hasFDerivAt.comp (0 : P) h
  have hs' : HasFDerivAt (fun b : P => τ a (τ b u))
      ((τ a).toContinuousLinearMap.comp D) (a-a) := by
    simpa only [sub_self, Function.comp_def, LinearIsometry.coe_toContinuousLinearMap] using hs
  have hsub : HasFDerivAt (fun b : P => b-a) (ContinuousLinearMap.id ℝ P) a := by
    simpa only [id_eq] using (hasFDerivAt_id a).sub_const a
  have hd := HasFDerivAt.comp (f := fun b : P => b-a) a hs' hsub
  have he : (fun b : P => τ a (τ (b-a) u)) = fun b : P => τ b u := by
    funext b
    rw [hadd]
    congr 1
    abel_nf
  simpa only [Function.comp_def, id_eq, sub_self, he, ContinuousLinearMap.comp_id] using hd

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem orbits_tendstoUniformly (τ : P → E →ₗᵢ[ℝ] E) {ι : Type*} {l : Filter ι}
    (u : ι → E) (v : E) (hu : Tendsto u l (𝓝 v)) :
    TendstoUniformly (fun n a => τ a (u n)) (fun a => τ a v) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hu.eventually (Metric.ball_mem_nhds v hε)] with n hn a
  rw [(τ a).dist_map]
  simpa only [Metric.mem_ball, dist_comm] using hn

theorem derivatives_tendstoUniformly (τ : P → E →ₗᵢ[ℝ] E) {ι : Type*} {l : Filter ι}
    (D : ι → P →L[ℝ] E) (D₀ : P →L[ℝ] E) (hD : Tendsto D l (𝓝 D₀)) :
    TendstoUniformly (fun n a => (τ a).toContinuousLinearMap.comp (D n))
      (fun a => (τ a).toContinuousLinearMap.comp D₀) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hD.eventually (Metric.ball_mem_nhds D₀ hε)] with n hn a
  have hb : dist ((τ a).toContinuousLinearMap.comp D₀)
      ((τ a).toContinuousLinearMap.comp (D n)) ≤ dist D₀ (D n) := by
    rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map] using (D₀-D n).le_opNorm v
  exact hb.trans_lt (by simpa only [Metric.mem_ball, dist_comm] using hn)

/-- Derivatives of an isometric orbit form a closed operator. -/
theorem hasFDerivAt_limit (τ : P → E →ₗᵢ[ℝ] E)
    (hadd : ∀ a b u, τ a (τ b u) = τ (a+b) u) (hzero : ∀ u, τ 0 u = u)
    (u : ℕ → E) (D : ℕ → P →L[ℝ] E) (u₀ : E) (D₀ : P →L[ℝ] E)
    (h : ∀ n, HasFDerivAt (fun a => τ a (u n)) (D n) 0)
    (hu : Tendsto u atTop (𝓝 u₀)) (hD : Tendsto D atTop (𝓝 D₀)) :
    HasFDerivAt (fun a => τ a u₀) D₀ 0 := by
  have hh := hasFDerivAt_of_tendstoUniformly (derivatives_tendstoUniformly τ D D₀ hD)
    (fun n a => hasFDerivAt_all τ hadd (u n) (D n) (h n) a)
    (fun a => (τ a).continuous.continuousAt.tendsto.comp hu) (0 : P)
  have hz : (τ 0).toContinuousLinearMap.comp D₀ = D₀ := by
    ext a
    exact hzero (D₀ a)
  rwa [hz] at hh

end EulerIsometricAction
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine ordinary-space L² translations and closedness of their full derivative. -/

noncomputable section


namespace EulerLpTranslation

open MeasureTheory EulerSmoothLimit Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev L2Space (V : Type*) [NormedAddCommGroup V] := Lp V 2 (volume : Measure Space)

def translation (a : Space) : L2Space V →ₗᵢ[ℝ] L2Space V :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : Space => x+a) (measurePreserving_add_right volume a)

theorem translation_ae (a : Space) (u : L2Space V) :
    translation a u =ᵐ[volume] fun x => u (x+a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume a)

@[simp] theorem translation_zero (u : L2Space V) : translation 0 u = u := by
  apply Lp.ext
  filter_upwards [translation_ae 0 u] with x hx
  simpa only [add_zero] using hx

theorem translation_add (a b : Space) (u : L2Space V) :
    translation a (translation b u) = translation (a+b) u := by
  apply Lp.ext
  filter_upwards [translation_ae a (translation b u),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae (translation_ae b u),
    translation_ae (a+b) u] with x ha hb hab
  rw [ha, hb, hab, add_assoc]

theorem translation_continuous (u : L2Space V) : Continuous (fun a : Space => translation a u) := by
  let g : Space → C(Space, Space) := fun a => ⟨fun x => x+a, continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hg
    (fun a => measurePreserving_add_right (volume : Measure Space) a) (by norm_num)

theorem translation_norm_le (a : Space) :
    ‖(translation (V := V) a).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map, one_mul, le_refl]

theorem translation_hasFDerivAt_all (u : L2Space V) (D : Space →L[ℝ] L2Space V)
    (h : HasFDerivAt (fun a : Space => translation a u) D 0) (a : Space) :
    HasFDerivAt (fun b : Space => translation b u)
      ((translation a).toContinuousLinearMap.comp D) a :=
  EulerIsometricAction.hasFDerivAt_all translation translation_add u D h a

theorem translation_orbits_tendstoUniformly {ι : Type*} {l : Filter ι}
    (u : ι → L2Space V) (v : L2Space V) (hu : Tendsto u l (𝓝 v)) :
    TendstoUniformly (fun n a => translation a (u n)) (fun a => translation a v) l :=
  EulerIsometricAction.orbits_tendstoUniformly translation u v hu

theorem translation_derivatives_tendstoUniformly {ι : Type*} {l : Filter ι}
    (D : ι → Space →L[ℝ] L2Space V) (D₀ : Space →L[ℝ] L2Space V)
    (hD : Tendsto D l (𝓝 D₀)) :
    TendstoUniformly (fun n a => (translation a).toContinuousLinearMap.comp (D n))
      (fun a => (translation a).toContinuousLinearMap.comp D₀) l :=
  EulerIsometricAction.derivatives_tendstoUniformly translation D D₀ hD

/-- Convergent ordinary L² fields and their actual translation derivatives have the expected derivative in the limit. -/
theorem translation_hasFDerivAt_limit (u : ℕ → L2Space V)
    (D : ℕ → Space →L[ℝ] L2Space V) (u₀ : L2Space V) (D₀ : Space →L[ℝ] L2Space V)
    (h : ∀ n, HasFDerivAt (fun a : Space => translation a (u n)) (D n) 0)
    (hu : Tendsto u atTop (𝓝 u₀)) (hD : Tendsto D atTop (𝓝 D₀)) :
    HasFDerivAt (fun a : Space => translation a u₀) D₀ 0 :=
  EulerIsometricAction.hasFDerivAt_limit translation translation_add translation_zero u D u₀ D₀ h hu hD

end EulerLpTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Continuous matrix fields act as genuine bounded operators on ordinary R³ L². -/

noncomputable section

namespace EulerMeanCoefficients

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerLiftedPressure
open scoped NNReal BoundedContinuousFunction

abbrev Field := Space →ᵇ (Space →L[ℝ] Space)

def multiplier (A : Field) : L2 →L[ℝ] L2 :=
  coefficientOperator A A.continuous.aestronglyMeasurable ‖A‖₊ A.norm_coe_le_norm

theorem multiplier_ae (A : Field) (u : L2) :
    multiplier A u =ᵐ[volume] fun x => A x (u x) :=
  coefficientOperator_ae A A.continuous.aestronglyMeasurable ‖A‖₊ A.norm_coe_le_norm u

theorem multiplier_norm_le (A : Field) : ‖multiplier A‖ ≤ ‖A‖ :=
  coefficientOperator_norm_le A A.continuous.aestronglyMeasurable ‖A‖₊ A.norm_coe_le_norm

theorem multiplier_add (A B : Field) : multiplier (A+B) = multiplier A + multiplier B := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [multiplier_ae (A+B) u, multiplier_ae A u, multiplier_ae B u,
    Lp.coeFn_add (multiplier A u) (multiplier B u)] with x hab ha hb hs
  change (multiplier (A+B) u) x = (multiplier A u + multiplier B u) x
  rw [hab, hs]
  simp only [Pi.add_apply]
  rw [ha, hb]
  rfl

theorem multiplier_smul (c : ℝ) (A : Field) : multiplier (c • A) = c • multiplier A := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [multiplier_ae (c • A) u, multiplier_ae A u,
    Lp.coeFn_smul c (multiplier A u)] with x hca ha hs
  change (multiplier (c • A) u) x = (c • multiplier A u) x
  rw [hca, hs]
  simp only [Pi.smul_apply]
  rw [ha]
  rfl

def multiplierLinear : Field →ₗ[ℝ] (L2 →L[ℝ] L2) where
  toFun := multiplier
  map_add' := multiplier_add
  map_smul' := multiplier_smul

/-- Uniform coefficient convergence implies operator-norm convergence by this CLM. -/
def multiplierMap : Field →L[ℝ] (L2 →L[ℝ] L2) where
  toLinearMap := multiplierLinear
  cont := AddMonoidHomClass.continuous_of_bound multiplierLinear 1 (fun A => by
    change ‖multiplier A‖ ≤ 1 * ‖A‖
    simpa only [one_mul] using multiplier_norm_le A)

@[simp] theorem multiplierMap_apply (A : Field) : multiplierMap A = multiplier A := rfl

theorem multiplier_one : multiplier (1 : Field) = ContinuousLinearMap.id ℝ L2 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [multiplier_ae (1 : Field) u] with x hx
  exact hx

theorem multiplier_mul (A B : Field) :
    multiplier (A*B) = (multiplier A).comp (multiplier B) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [multiplier_ae (A*B) u, multiplier_ae A (multiplier B u),
    multiplier_ae B u] with x hab ha hb
  change (multiplier (A*B) u) x = (multiplier A (multiplier B u)) x
  rw [hab, ha, hb]
  rfl

theorem multiplier_inverse (A B : Field) (hAB : ∀ x v, A x (B x v) = v) (u : L2) :
    multiplier A (multiplier B u) = u := by
  apply Lp.ext
  filter_upwards [multiplier_ae A (multiplier B u), multiplier_ae B u] with x ha hb
  rw [ha, hb, hAB]

theorem multiplier_adjoint (A B : Field) (hB : ∀ x, B x = (A x).adjoint) :
    multiplier B = (multiplier A).adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae B u, multiplier_ae A v] with x hb ha
  rw [hb, ha, hB, ContinuousLinearMap.adjoint_inner_left]

theorem multiplier_eq_coefficientOperator (A : Field) (C : ℝ≥0)
    (hC : ∀ x, ‖A x‖ ≤ C) :
    multiplier A = coefficientOperator A A.continuous.aestronglyMeasurable C hC := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  exact (multiplier_ae A u).trans
    (coefficientOperator_ae A A.continuous.aestronglyMeasurable C hC u).symm

theorem multiplier_quadratic_upper (A : Field) (K : ℝ)
    (hA : ∀ x v, ⟪A x v, v⟫_ℝ ≤ K * ‖v‖^2) (u : L2) :
    ⟪multiplier A u, u⟫_ℝ ≤ K * ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    ← integral_const_mul]
  apply integral_mono_ae (MeasureTheory.L2.integrable_inner (multiplier A u) u)
    ((MeasureTheory.L2.integrable_inner u u).const_mul K)
  filter_upwards [multiplier_ae A u] with x hx
  rw [hx, real_inner_self_eq_norm_sq]
  exact hA x (u x)

end EulerMeanCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Translation invariance of the ordinary solenoidal projection

The nonoscillating inverse uses spatial difference quotients. These act on the
actual R³ L² space, preserve its weak divergence constraint, and commute with
the orthogonal solenoidal projection.
-/

noncomputable section

namespace EulerMeanSolenoidal

open MeasureTheory InnerProductSpace EulerSmoothLimit
open scoped ContDiff

def translation (a : Space) : L2 →ₗᵢ[ℝ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : Space => x + a)
    (measurePreserving_add_right (volume : Measure Space) a)

theorem translation_ae (a : Space) (u : L2) :
    translation a u =ᵐ[volume] fun x => u (x + a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume a)

theorem translation_add (a b : Space) (u : L2) :
    translation a (translation b u) = translation (a + b) u := by
  apply Lp.ext
  filter_upwards [translation_ae a (translation b u),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
      (translation_ae b u), translation_ae (a + b) u] with x hx hy hz
  rw [hx, hy, hz, add_assoc]

@[simp] theorem translation_zero (u : L2) : translation 0 u = u := by
  apply Lp.ext
  filter_upwards [translation_ae 0 u] with x hx
  simpa only [add_zero] using hx

theorem gradient_translated (a : Space) (φ : Space → ℝ) (x : Space) :
    gradient (fun y => φ (y + a)) x = gradient φ (x + a) := by
  simp only [gradient, fderiv_comp_add_right]

theorem translated_generator (a : Space) {g : L2} (hg : g ∈ gradientGenerators) :
    translation a g ∈ gradientGenerators := by
  obtain ⟨φ, hc, hs, hg⟩ := hg
  refine ⟨fun x => φ (x + a), hc.comp_homeomorph (Homeomorph.addRight a),
    hs.comp (contDiff_id.add contDiff_const), ?_⟩
  filter_upwards [translation_ae a g,
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae hg]
    with x hx hy
  rw [hx, hy, gradient_translated]

theorem translation_gradient_mem (a : Space) {g : L2} (hg : g ∈ gradientSpace) :
    translation a g ∈ gradientSpace := by
  let τ := (translation a).toContinuousLinearMap
  have hspan : Submodule.span ℝ gradientGenerators ≤ gradientSpace.comap τ.toLinearMap := by
    apply Submodule.span_le.2
    intro f hf
    exact (Submodule.span ℝ gradientGenerators).le_topologicalClosure
      (Submodule.subset_span (translated_generator a hf))
  exact (Submodule.span ℝ gradientGenerators).topologicalClosure_minimal hspan
    (gradientSpace_closed.preimage τ.continuous) hg

theorem translation_solenoidal_mem (a : Space) {u : L2} (hu : u ∈ solenoidalSpace) :
    translation a u ∈ solenoidalSpace := by
  intro g hg
  calc
    ⟪g, translation a u⟫_ℝ =
        ⟪translation a (translation (-a) g), translation a u⟫_ℝ := by
      rw [translation_add, add_neg_cancel, translation_zero]
    _ = ⟪translation (-a) g, u⟫_ℝ := (translation a).inner_map_map _ _
    _ = 0 := hu _ (translation_gradient_mem (-a) hg)

theorem solenoidalSpace_map_translation (a : Space) :
    solenoidalSpace.map (translation a).toLinearMap = solenoidalSpace := by
  apply le_antisymm
  · rintro u ⟨v, hv, rfl⟩
    exact translation_solenoidal_mem a hv
  · intro u hu
    refine ⟨translation (-a) u, translation_solenoidal_mem (-a) hu, ?_⟩
    change translation a (translation (-a) u) = u
    rw [translation_add, add_neg_cancel, translation_zero]

/-- Ordinary Helmholtz projection commutes with every spatial translation. -/
theorem solenoidalProjection_translation (a : Space) (u : L2) :
    translation a (solenoidalProjection u) = solenoidalProjection (translation a u) := by
  have hmap := solenoidalSpace_map_translation a
  let : (solenoidalSpace.map (translation a).toLinearMap).HasOrthogonalProjection := by
    rw [hmap]
    infer_instance
  simpa only [solenoidalProjection, hmap] using
    (translation a).map_starProjection solenoidalSpace u

end EulerMeanSolenoidal
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine ordinary-space cutoff-curl dual estimate. All spatial norms and
integrals in this file use Lebesgue measure on Euclidean three-space. -/

noncomputable section

namespace EulerMeanCutoffCurl

open MeasureTheory EulerSmoothLimit EulerVectorCalculus
open scoped ContDiff ENNReal NNReal

/-- Curl of a vector-valued field, using the existing coordinate curl. -/
def vectorCurl (f : Space → Space) : Space → Space :=
  curl (fun i x => f x i)

/-- The fixed homogeneous Sobolev constant for dimension three and exponent two. -/
def sobolevConstant : ℝ≥0 :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2

/-- The ordinary homogeneous Sobolev inequality, with no dependence on support size. -/
theorem homogeneous_sobolev (f : Space → Space)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    lpNorm f 6 volume ≤ (sobolevConstant : ℝ) * lpNorm (fderiv ℝ f) 2 volume := by
  have hd : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).continuous
  have hdm : MemLp (fderiv ℝ f) 2 volume := hd.memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure Space)
    (hf.of_le ENat.LEInfty.out : ContDiff ℝ 1 f) hfc (p := 2) (p' := 6)
    (by norm_num) (by simp [Space]) (by norm_num [Space])
  have hr := ENNReal.toReal_mono (by finiteness [hdm.eLpNorm_ne_top]) h
  simpa [ENNReal.toReal_mul, ENNReal.coe_toReal,
    toReal_eLpNorm hf.continuous.aestronglyMeasurable,
    toReal_eLpNorm hd.aestronglyMeasurable, sobolevConstant] using hr

/-- A three-vector's Euclidean norm is at most the sum of its component norms. -/
theorem norm_le_sum_coordinates (v : Space) : ‖v‖ ≤ ∑ i : Fin 3, ‖v i‖ := by
  have hv : (∑ i : Fin 3, EuclideanSpace.single i (v i)) = v := by
    ext j
    simp
  calc
    ‖v‖ = ‖∑ i : Fin 3, EuclideanSpace.single i (v i)‖ := by rw [hv]
    _ ≤ ∑ i : Fin 3, ‖EuclideanSpace.single i (v i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, ‖v i‖ := by simp

/-- The coordinate definition of curl is bounded by six times the full derivative norm. -/
theorem norm_vectorCurl_le (f : Space → Space) (x : Space)
    (hf : DifferentiableAt ℝ f x) :
    ‖vectorCurl f x‖ ≤ 6 * ‖fderiv ℝ f x‖ := by
  have hc (i j : Fin 3) :
      ‖partialDerivative (fun y => f y i) j x‖ ≤ ‖fderiv ℝ f x‖ := by
    rw [partialDerivative, fderiv_coordinate f x hf]
    exact (PiLp.norm_apply_le _ i).trans (by
      simpa using ((fderiv ℝ f x).le_opNorm (EuclideanSpace.single j 1)))
  calc
    ‖vectorCurl f x‖ ≤ ∑ i : Fin 3, ‖vectorCurl f x i‖ := norm_le_sum_coordinates _
    _ ≤ ∑ _i : Fin 3, (2 * ‖fderiv ℝ f x‖) := by
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sub_le _ _).trans (by linarith [hc (i+2) (i+1), hc (i+1) (i+2)])
    _ = 6 * ‖fderiv ℝ f x‖ := by simp; ring

/-- The actual cutoff product rule gives the pointwise bound used in the dual estimate. -/
theorem norm_cutoff_curl_le (ψ : Space → ℝ) (φ : Space → Space) (x : Space)
    (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x) :
    ‖vectorCurl (fun y => ψ y • φ y) x‖ ≤
      6 * (‖ψ x‖ * ‖fderiv ℝ φ x‖ + ‖fderiv ℝ ψ x‖ * ‖φ x‖) := by
  refine (norm_vectorCurl_le _ x (hψ.smul hφ)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [fderiv_smul hψ hφ]
  simpa only [norm_smul, ContinuousLinearMap.norm_smulRight_apply] using
    norm_add_le (ψ x • fderiv ℝ φ x) ((fderiv ℝ ψ x).smulRight (φ x))

/-- Hölder's inequality for the product of the pointwise norms, in real-valued Lp norms. -/
theorem lpNorm_norm_mul_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Space → E} {g : Space → F} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hf : MemLp f p volume) (hg : MemLp g q volume) :
    lpNorm (fun x => ‖f x‖ * ‖g x‖) r volume ≤ lpNorm f p volume * lpNorm g q volume := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := p) (q := q) (r := r)
    hf.aestronglyMeasurable hg.aestronglyMeasurable (fun a b => ‖a‖ * ‖b‖) 1
    (Filter.Eventually.of_forall fun x => by simp)
  have hr := ENNReal.toReal_mono (by finiteness [hf.eLpNorm_ne_top, hg.eLpNorm_ne_top]) h
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ * ‖g x‖) volume :=
    hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm
  simpa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_one, one_mul,
    toReal_eLpNorm hm,
    toReal_eLpNorm hf.aestronglyMeasurable, toReal_eLpNorm hg.aestronglyMeasurable] using hr

/-- Smooth compactly supported vector fields have square-integrable actual curl. -/
theorem vectorCurl_memLp (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : MemLp (vectorCurl f) 2 volume := by
  have hd : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).continuous
  have hdm : MemLp (fderiv ℝ f) 2 volume := hd.memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have hc : ContDiff ℝ ∞ (vectorCurl f) :=
    contDiff_curl _ ((contDiff_piLp 2).mp hf)
  exact hdm.of_le_mul hc.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x =>
      norm_vectorCurl_le f x ((hf.differentiable (by simp)).differentiableAt))

/-- The actual L² cutoff-curl estimate, retaining the two Hölder terms. -/
theorem cutoff_curl_lpNorm_le (ψ : Space → ℝ) (φ : Space → Space)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    lpNorm (vectorCurl (fun x => ψ x • φ x)) 2 volume ≤
      6 * (lpNorm ψ ∞ volume + (sobolevConstant : ℝ) * lpNorm (fderiv ℝ ψ) 3 volume) *
        lpNorm (fderiv ℝ φ) 2 volume := by
  let : ENNReal.HolderTriple 3 6 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add, ENNReal.toReal_inv]⟩
  have hψm : MemLp ψ ∞ volume := hψ.continuous.memLp_of_hasCompactSupport hψc
  have hφm : MemLp φ 6 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hψd : MemLp (fderiv ℝ ψ) 3 volume :=
    (hψ.fderiv_right (m := ∞) (by simp)).continuous.memLp_of_hasCompactSupport (hψc.fderiv ℝ)
  have hφd : MemLp (fderiv ℝ φ) 2 volume :=
    (hφ.fderiv_right (m := ∞) (by simp)).continuous.memLp_of_hasCompactSupport (hφc.fderiv ℝ)
  let a : Space → ℝ := fun x => ‖ψ x‖ * ‖fderiv ℝ φ x‖
  let b : Space → ℝ := fun x => ‖fderiv ℝ ψ x‖ * ‖φ x‖
  have ha : MemLp a 2 volume := hφd.norm.mul' hψm.norm
  have hb : MemLp b 2 volume := hφm.norm.mul' hψd.norm
  have hg : MemLp (fun x => 6 * (a x + b x)) 2 volume := (ha.add hb).const_mul 6
  calc
    lpNorm (vectorCurl (fun x => ψ x • φ x)) 2 volume ≤
        lpNorm (fun x => 6 * (a x + b x)) 2 volume :=
      lpNorm_mono_real hg (fun x => norm_cutoff_curl_le ψ φ x
        ((hψ.differentiable (by simp)).differentiableAt)
        ((hφ.differentiable (by simp)).differentiableAt))
    _ = 6 * lpNorm (a + b) 2 volume := by
      simpa [Pi.add_apply] using lpNorm_fun_natCast_mul 6 (a + b) 2 volume
    _ ≤ 6 * (lpNorm a 2 volume + lpNorm b 2 volume) :=
      mul_le_mul_of_nonneg_left (lpNorm_add_le ha (by norm_num)) (by norm_num)
    _ ≤ 6 * (lpNorm ψ ∞ volume * lpNorm (fderiv ℝ φ) 2 volume +
        lpNorm (fderiv ℝ ψ) 3 volume * lpNorm φ 6 volume) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (lpNorm_norm_mul_le hψm hφd) (lpNorm_norm_mul_le hψd hφm)) (by norm_num)
    _ ≤ 6 * (lpNorm ψ ∞ volume * lpNorm (fderiv ℝ φ) 2 volume +
        lpNorm (fderiv ℝ ψ) 3 volume *
          ((sobolevConstant : ℝ) * lpNorm (fderiv ℝ φ) 2 volume)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (homogeneous_sobolev φ hφ hφc) lpNorm_nonneg)
    _ = 6 * (lpNorm ψ ∞ volume + (sobolevConstant : ℝ) * lpNorm (fderiv ℝ ψ) 3 volume) *
        lpNorm (fderiv ℝ φ) 2 volume := by ring

/-- The norm of a scalar gradient equals the norm of its Fréchet derivative. -/
theorem norm_gradient_eq_fderiv (ψ : Space → ℝ) (x : Space) :
    ‖gradient ψ x‖ = ‖fderiv ℝ ψ x‖ :=
  (InnerProductSpace.toDual ℝ Space).symm.norm_map _

/-- The L³ cutoff derivative norm can equivalently be written using its actual gradient. -/
theorem lpNorm_gradient_eq_fderiv (ψ : Space → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    lpNorm (gradient ψ) 3 volume = lpNorm (fderiv ℝ ψ) 3 volume := by
  have hd : Continuous (fderiv ℝ ψ) := (hψ.fderiv_right (m := ∞) (by simp)).continuous
  have hg : Continuous (gradient ψ) := (InnerProductSpace.toDual ℝ Space).symm.continuous.comp hd
  rw [← lpNorm_norm hg.aestronglyMeasurable, ← lpNorm_norm hd.aestronglyMeasurable]
  congr 1
  funext x
  exact norm_gradient_eq_fderiv ψ x

/-- A dimension-only constant, independent of the cutoff, test field, and support radii. -/
def cutoffCurlConstant : ℝ := 6 * (1 + (sobolevConstant : ℝ))

theorem cutoffCurlConstant_pos : 0 < cutoffCurlConstant := by
  unfold cutoffCurlConstant
  positivity

/-- The source's ordinary-space cutoff-curl bound with the actual gradient L³ norm. -/
theorem cutoff_curl_bound (ψ : Space → ℝ) (φ : Space → Space)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    lpNorm (vectorCurl (fun x => ψ x • φ x)) 2 volume ≤
      cutoffCurlConstant * (lpNorm ψ ∞ volume + lpNorm (gradient ψ) 3 volume) *
        lpNorm (fderiv ℝ φ) 2 volume := by
  rw [lpNorm_gradient_eq_fderiv ψ hψ]
  refine (cutoff_curl_lpNorm_le ψ φ hψ hψc hφ hφc).trans ?_
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  have ha : 0 ≤ lpNorm ψ ∞ volume := lpNorm_nonneg
  have hb : 0 ≤ lpNorm (fderiv ℝ ψ) 3 volume := lpNorm_nonneg
  have hc : 0 ≤ (sobolevConstant : ℝ) := NNReal.coe_nonneg _
  unfold cutoffCurlConstant
  nlinarith [mul_nonneg hc ha]

/-- The distributional cutoff-curl functional on an arbitrary genuine L² field.
No derivative or divergence condition on `z` is required. -/
theorem integral_cutoff_curl_bound (ψ : Space → ℝ) (φ : Space → Space)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (z : Lp Space 2 (volume : Measure Space)) :
    |∫ x, inner ℝ (z x) (vectorCurl (fun y => ψ y • φ y) x)| ≤
      cutoffCurlConstant * (lpNorm ψ ∞ volume + lpNorm (gradient ψ) 3 volume) *
        ‖z‖ * lpNorm (fderiv ℝ φ) 2 volume := by
  have hprod : ContDiff ℝ ∞ (fun y => ψ y • φ y) := hψ.smul hφ
  have hpc : HasCompactSupport (fun y => ψ y • φ y) := hφc.smul_left (f := ψ)
  have hm : MemLp (vectorCurl (fun y => ψ y • φ y)) 2 volume :=
    vectorCurl_memLp _ hprod hpc
  let v : Lp Space 2 (volume : Measure Space) := hm.toLp _
  have hv : ‖v‖ = lpNorm (vectorCurl (fun y => ψ y • φ y)) 2 volume := by
    rw [Lp.norm_toLp, toReal_eLpNorm hm.aestronglyMeasurable]
  have he : (∫ x, inner ℝ (z x) (vectorCurl (fun y => ψ y • φ y) x)) = inner ℝ z v := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
  calc
    |∫ x, inner ℝ (z x) (vectorCurl (fun y => ψ y • φ y) x)| = |inner ℝ z v| := congrArg abs he
    _ ≤ ‖z‖ * ‖v‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) z v
    _ ≤ ‖z‖ * (cutoffCurlConstant * (lpNorm ψ ∞ volume + lpNorm (gradient ψ) 3 volume) *
        lpNorm (fderiv ℝ φ) 2 volume) := by
      rw [hv]
      exact mul_le_mul_of_nonneg_left (cutoff_curl_bound ψ φ hψ hψc hφ hφc) (norm_nonneg z)
    _ = cutoffCurlConstant * (lpNorm ψ ∞ volume + lpNorm (gradient ψ) 3 volume) *
        ‖z‖ * lpNorm (fderiv ℝ φ) 2 volume := by ring

end EulerMeanCutoffCurl
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual homogeneous first-order test space on ordinary Euclidean three-space. -/

noncomputable section

namespace EulerMeanGradientTest

open MeasureTheory EulerSmoothLimit EulerMeanSolenoidal EulerMeanCutoffCurl
open scoped ContDiff ENNReal NNReal

/-- Smooth compactly supported vector fields, as a genuine function submodule. -/
def testSpace : Submodule ℝ (Space → Space) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, by
    change IsCompact (tsupport (0 : Space → Space))
    simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c f hf := ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

abbrev Test := ↥testSpace

theorem Test.smooth (f : Test) : ContDiff ℝ ∞ (f : Space → Space) := f.property.1

theorem Test.compact (f : Test) : HasCompactSupport (f : Space → Space) := f.property.2

theorem Test.column_memLp (f : Test) (i : Fin 3) :
    MemLp (fun x => fderiv ℝ (f : Space → Space) x (EuclideanSpace.single i 1)) 2 volume := by
  exact ((f.smooth.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const).memLp_of_hasCompactSupport
    (f.compact.fderiv_apply ℝ (EuclideanSpace.single i 1))

/-- A genuine distributional/classical derivative column as an L² vector field. -/
def derivativeColumn (f : Test) (i : Fin 3) : L2 :=
  (f.column_memLp i).toLp _

theorem derivativeColumn_ae (f : Test) (i : Fin 3) :
    derivativeColumn f i =ᵐ[volume]
      fun x => fderiv ℝ (f : Space → Space) x (EuclideanSpace.single i 1) :=
  (f.column_memLp i).coeFn_toLp

theorem derivativeColumn_add (f g : Test) (i : Fin 3) :
    derivativeColumn (f + g) i = derivativeColumn f i + derivativeColumn g i := by
  apply Lp.ext
  filter_upwards [derivativeColumn_ae (f+g) i, derivativeColumn_ae f i,
    derivativeColumn_ae g i, Lp.coeFn_add (derivativeColumn f i) (derivativeColumn g i)]
    with x hfg hf hg ha
  simp only [Pi.add_apply] at ha
  rw [hfg, ha, hf, hg]
  change fderiv ℝ ((f : Space → Space) + (g : Space → Space)) x _ = _
  rw [fderiv_add ((f.smooth.differentiable (by simp)).differentiableAt)
    ((g.smooth.differentiable (by simp)).differentiableAt)]
  rfl

theorem derivativeColumn_smul (c : ℝ) (f : Test) (i : Fin 3) :
    derivativeColumn (c • f) i = c • derivativeColumn f i := by
  apply Lp.ext
  filter_upwards [derivativeColumn_ae (c • f) i, derivativeColumn_ae f i,
    Lp.coeFn_smul c (derivativeColumn f i)] with x hcf hf hs
  simp only [Pi.smul_apply] at hs
  rw [hcf, hs, hf]
  change fderiv ℝ (c • (f : Space → Space)) x _ = _
  rw [fderiv_const_smul ((f.smooth.differentiable (by simp)).differentiableAt) c]
  rfl

/-- The Hilbert space of three L² derivative columns, with the Frobenius norm. -/
abbrev GradientTensor := PiLp 2 (fun _ : Fin 3 => L2)

/-- The actual gradient map on compact smooth vector tests. -/
def testGradient : Test →ₗ[ℝ] GradientTensor where
  toFun f := WithLp.toLp 2 (fun i => derivativeColumn f i)
  map_add' f g := by ext i : 1; exact derivativeColumn_add f g i
  map_smul' c f := by ext i : 1; exact derivativeColumn_smul c f i

theorem testGradient_apply (f : Test) (i : Fin 3) :
    testGradient f i = derivativeColumn f i := rfl

/-- The operator norm is bounded by the sum of the Euclidean derivative-column norms. -/
theorem opNorm_le_sum_columns (A : Space →L[ℝ] Space) :
    ‖A‖ ≤ ∑ i : Fin 3, ‖A (EuclideanSpace.single i 1)‖ := by
  apply A.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro v
  have hv : (∑ i : Fin 3, v i • (EuclideanSpace.single i 1 : Space)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  calc
    ‖A v‖ = ‖∑ i : Fin 3, v i • A (EuclideanSpace.single i 1)‖ := by
      congr 1
      calc
        A v = A (∑ i : Fin 3, v i • (EuclideanSpace.single i 1 : Space)) := congrArg A hv.symm
        _ = _ := by simp only [map_sum, map_smul]
    _ ≤ ∑ i : Fin 3, ‖v i • A (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, ‖v i‖ * ‖A (EuclideanSpace.single i 1)‖ := by simp only [norm_smul]
    _ ≤ ∑ i : Fin 3, ‖v‖ * ‖A (EuclideanSpace.single i 1)‖ :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
        (PiLp.norm_apply_le v i) (norm_nonneg _))
    _ = (∑ i : Fin 3, ‖A (EuclideanSpace.single i 1)‖) * ‖v‖ := by
      rw [← Finset.mul_sum, mul_comm]

/-- The derivative norm used by the cutoff bound is controlled by the actual Hilbert gradient norm. -/
theorem lpNorm_fderiv_le_gradient (f : Test) :
    lpNorm (fderiv ℝ (f : Space → Space)) 2 volume ≤ 3 * ‖testGradient f‖ := by
  let a : Fin 3 → Space → ℝ := fun i x =>
    ‖fderiv ℝ (f : Space → Space) x (EuclideanSpace.single i 1)‖
  have ha (i : Fin 3) : MemLp (a i) 2 volume := (f.column_memLp i).norm
  have hsum : MemLp (∑ i : Fin 3, a i) 2 volume := memLp_finsetSum' Finset.univ (fun i _ => ha i)
  calc
    lpNorm (fderiv ℝ (f : Space → Space)) 2 volume ≤ lpNorm (∑ i : Fin 3, a i) 2 volume :=
      lpNorm_mono_real hsum (fun x => by
        simpa [a] using (opNorm_le_sum_columns (fderiv ℝ (f : Space → Space) x)))
    _ ≤ ∑ i : Fin 3, lpNorm (a i) 2 volume := lpNorm_sum_le (fun i _ => ha i) (by norm_num)
    _ = ∑ i : Fin 3, ‖derivativeColumn f i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [derivativeColumn, Lp.norm_toLp, toReal_eLpNorm (f.column_memLp i).aestronglyMeasurable]
      exact lpNorm_norm (f.column_memLp i).aestronglyMeasurable 2
    _ ≤ ∑ _i : Fin 3, ‖testGradient f‖ :=
      Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le (testGradient f) i)
    _ = 3 * ‖testGradient f‖ := by simp

/-- Homogeneous H¹ is the closed subspace generated by actual compact test gradients. -/
def homogeneousSpace : Submodule ℝ GradientTensor := testGradient.range.topologicalClosure

instance : CompleteSpace homogeneousSpace := testGradient.range.isClosed_topologicalClosure.completeSpace_coe

/-- The dense map from genuine tests into the homogeneous Hilbert space. -/
def homogeneousGradient : Test →ₗ[ℝ] homogeneousSpace :=
  testGradient.codRestrict homogeneousSpace
    (fun f => testGradient.range.le_topologicalClosure (LinearMap.mem_range_self _ f))

theorem homogeneousGradient_dense : DenseRange homogeneousGradient := by
  rw [DenseRange, Subtype.dense_iff]
  rw [← Set.range_comp]
  exact fun _ hx => hx

end EulerMeanGradientTest
end
end EulerChunkUnit

section EulerChunkUnit

/-! Construction of the actual mean boundary operator by homogeneous-gradient
completion and the Hilbert adjoint. No bounded inverse Laplacian on L² is assumed. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanGradientTest
open scoped ContDiff ENNReal NNReal

/-- The only cutoff data: an actual compactly supported smooth scalar function. -/
structure Cutoff where
  field : Space → ℝ
  smooth : ContDiff ℝ ∞ field
  compact : HasCompactSupport field

/-- Coordinate antisymmetrization of a genuine derivative. -/
def curlMatrix (A : Space →L[ℝ] Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    (A (EuclideanSpace.single (i+1) 1)) (i+2) -
      (A (EuclideanSpace.single (i+2) 1)) (i+1))

theorem vectorCurl_eq_matrix (f : Space → Space) (x : Space)
    (hf : DifferentiableAt ℝ f x) : vectorCurl f x = curlMatrix (fderiv ℝ f x) := by
  ext i
  simp only [vectorCurl, curl_apply, partialDerivative, fderiv_coordinate f x hf, curlMatrix]

theorem curlMatrix_add (A B : Space →L[ℝ] Space) :
    curlMatrix (A+B) = curlMatrix A + curlMatrix B := by
  ext i
  simp only [curlMatrix, add_apply, PiLp.add_apply]
  ring

theorem curlMatrix_smul (c : ℝ) (A : Space →L[ℝ] Space) :
    curlMatrix (c • A) = c • curlMatrix A := by
  ext i
  simp only [curlMatrix, smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem vectorCurl_add (f g : Space → Space)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    vectorCurl (f+g) = vectorCurl f + vectorCurl g := by
  funext x
  rw [vectorCurl_eq_matrix _ x ((hf x).add (hg x)), fderiv_add (hf x) (hg x), curlMatrix_add,
    ← vectorCurl_eq_matrix f x (hf x), ← vectorCurl_eq_matrix g x (hg x)]
  rfl

theorem vectorCurl_smul (c : ℝ) (f : Space → Space) (hf : Differentiable ℝ f) :
    vectorCurl (c • f) = c • vectorCurl f := by
  funext x
  rw [vectorCurl_eq_matrix _ x ((hf x).const_smul c), fderiv_const_smul (hf x) c,
    curlMatrix_smul, ← vectorCurl_eq_matrix f x (hf x)]
  rfl

theorem testCurl_memLp (χ : Cutoff) (f : Test) :
    MemLp (vectorCurl (fun x => χ.field x • (f : Space → Space) x)) 2 volume :=
  vectorCurl_memLp _ (χ.smooth.smul f.smooth) (f.compact.smul_left (f := χ.field))

/-- The literal curl of the cutoff times a compact vector test, in ordinary L². -/
def testCurl (χ : Cutoff) (f : Test) : L2 := (testCurl_memLp χ f).toLp _

theorem testCurl_ae (χ : Cutoff) (f : Test) :
    testCurl χ f =ᵐ[volume] vectorCurl (fun x => χ.field x • (f : Space → Space) x) :=
  (testCurl_memLp χ f).coeFn_toLp

theorem testCurl_add (χ : Cutoff) (f g : Test) :
    testCurl χ (f+g) = testCurl χ f + testCurl χ g := by
  apply Lp.ext
  filter_upwards [testCurl_ae χ (f+g), testCurl_ae χ f, testCurl_ae χ g,
    Lp.coeFn_add (testCurl χ f) (testCurl χ g)] with x hfg hf hg ha
  simp only [Pi.add_apply] at ha
  rw [hfg, ha, hf, hg]
  have hadd : (fun y => χ.field y • (↑(f+g) : Space → Space) y) =
      (fun y => χ.field y • (f : Space → Space) y) +
        (fun y => χ.field y • (g : Space → Space) y) := by
    funext y
    exact smul_add _ _ _
  have hdf : Differentiable ℝ (fun y => χ.field y • (f : Space → Space) y) :=
    (χ.smooth.smul f.smooth).differentiable (by simp)
  have hdg : Differentiable ℝ (fun y => χ.field y • (g : Space → Space) y) :=
    (χ.smooth.smul g.smooth).differentiable (by simp)
  rw [hadd]
  exact congrFun (vectorCurl_add _ _ hdf hdg) x

theorem testCurl_smul (χ : Cutoff) (c : ℝ) (f : Test) :
    testCurl χ (c • f) = c • testCurl χ f := by
  apply Lp.ext
  filter_upwards [testCurl_ae χ (c • f), testCurl_ae χ f,
    Lp.coeFn_smul c (testCurl χ f)] with x hcf hf hs
  simp only [Pi.smul_apply] at hs
  rw [hcf, hs, hf]
  have hsmul : (fun y => χ.field y • (↑(c • f) : Space → Space) y) =
      c • (fun y => χ.field y • (f : Space → Space) y) := by
    funext y
    exact smul_comm (χ.field y) c ((f : Space → Space) y)
  have hdf : Differentiable ℝ (fun y => χ.field y • (f : Space → Space) y) :=
    (χ.smooth.smul f.smooth).differentiable (by simp)
  rw [hsmul]
  exact congrFun (vectorCurl_smul c _ hdf) x

/-- The actual linear cutoff-curl operation on vector tests. -/
def testCurlLinear (χ : Cutoff) : Test →ₗ[ℝ] L2 where
  toFun := testCurl χ
  map_add' := testCurl_add χ
  map_smul' := testCurl_smul χ

/-- The proved cutoff-dependent bound on the homogeneous space. -/
def cutoffBound (χ : Cutoff) : ℝ :=
  3 * cutoffCurlConstant *
    (lpNorm χ.field ∞ volume + lpNorm (gradient χ.field) 3 volume)

theorem cutoffBound_nonneg (χ : Cutoff) : 0 ≤ cutoffBound χ := by
  unfold cutoffBound
  exact mul_nonneg (mul_nonneg (by norm_num) cutoffCurlConstant_pos.le)
    (add_nonneg lpNorm_nonneg lpNorm_nonneg)

theorem testCurl_bound (χ : Cutoff) (f : Test) :
    ‖testCurlLinear χ f‖ ≤ cutoffBound χ * ‖homogeneousGradient f‖ := by
  change ‖testCurl χ f‖ ≤ _
  rw [testCurl, Lp.norm_toLp, toReal_eLpNorm (testCurl_memLp χ f).aestronglyMeasurable]
  calc
    _ ≤ cutoffCurlConstant *
        (lpNorm χ.field ∞ volume + lpNorm (gradient χ.field) 3 volume) *
          lpNorm (fderiv ℝ (f : Space → Space)) 2 volume :=
      cutoff_curl_bound χ.field f χ.smooth χ.compact f.smooth f.compact
    _ ≤ cutoffCurlConstant *
        (lpNorm χ.field ∞ volume + lpNorm (gradient χ.field) 3 volume) *
          (3 * ‖testGradient f‖) :=
      mul_le_mul_of_nonneg_left (lpNorm_fderiv_le_gradient f)
        (mul_nonneg cutoffCurlConstant_pos.le (add_nonneg lpNorm_nonneg lpNorm_nonneg))
    _ = cutoffBound χ * ‖homogeneousGradient f‖ := by
      change _ = cutoffBound χ * ‖testGradient f‖
      unfold cutoffBound
      ring

/-- The bounded extension of actual cutoff-curl to the homogeneous Hilbert space. -/
def cutoffCurl (χ : Cutoff) : homogeneousSpace →L[ℝ] L2 :=
  (testCurlLinear χ).extendOfNorm homogeneousGradient

theorem cutoffCurl_on_test (χ : Cutoff) (f : Test) :
    cutoffCurl χ (homogeneousGradient f) = testCurl χ f :=
  LinearMap.extendOfNorm_eq homogeneousGradient_dense ⟨cutoffBound χ, testCurl_bound χ⟩ f

theorem cutoffCurl_norm_le (χ : Cutoff) : ‖cutoffCurl χ‖ ≤ cutoffBound χ :=
  LinearMap.opNorm_extendOfNorm_le homogeneousGradient_dense (cutoffBound_nonneg χ) (testCurl_bound χ)

/-- The Riesz/weak-Newtonian representation of the cutoff curl functional. -/
def weakPotential (χ : Cutoff) : L2 →L[ℝ] homogeneousSpace := (cutoffCurl χ).adjoint

/-- The represented functional agrees exactly with the source's distributional pairing. -/
theorem weakPotential_pairing (χ : Cutoff) (z : L2) (f : Test) :
    ⟪weakPotential χ z, homogeneousGradient f⟫_ℝ =
      ∫ x, ⟪z x, vectorCurl (fun y => χ.field y • (f : Space → Space) y) x⟫_ℝ := by
  rw [weakPotential, ContinuousLinearMap.adjoint_inner_left, cutoffCurl_on_test, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testCurl_ae χ f] with x hx
  rw [hx]

theorem weakPotential_norm_le (χ : Cutoff) (z : L2) :
    ‖weakPotential χ z‖ ≤ cutoffBound χ * ‖z‖ := by
  refine ((weakPotential χ).le_opNorm z).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
  change ‖(cutoffCurl χ).adjoint‖ ≤ cutoffBound χ
  rw [LinearIsometryEquiv.norm_map]
  exact cutoffCurl_norm_le χ

/-- Compact vector tests determine the weak potential uniquely in the actual homogeneous space. -/
theorem weakPotential_unique (χ : Cutoff) (z : L2) (u : homogeneousSpace)
    (hu : ∀ f : Test, ⟪u, homogeneousGradient f⟫_ℝ =
      ∫ x, ⟪z x, vectorCurl (fun y => χ.field y • (f : Space → Space) y) x⟫_ℝ) :
    u = weakPotential χ z := by
  apply ext_inner_right ℝ
  intro v
  refine homogeneousGradient_dense.induction_on v ?_ ?_
  · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  · intro f
    exact (hu f).trans (weakPotential_pairing χ z f).symm

/-- A genuine uniquely solvable weak Poisson/Riesz problem for the cutoff-curl functional. -/
theorem existsUnique_weakPotential (χ : Cutoff) (z : L2) :
    ∃! u : homogeneousSpace, ∀ f : Test, ⟪u, homogeneousGradient f⟫_ℝ =
      ∫ x, ⟪z x, vectorCurl (fun y => χ.field y • (f : Space → Space) y) x⟫_ℝ :=
  ⟨weakPotential χ z, weakPotential_pairing χ z, fun u hu => weakPotential_unique χ z u hu⟩

/-- The actual bounded positive mean boundary operator `Tχ Tχ*`. -/
def boundaryOperator (χ : Cutoff) : L2 →L[ℝ] L2 := (cutoffCurl χ).comp (weakPotential χ)

theorem boundaryOperator_pairing (χ : Cutoff) (z w : L2) :
    ⟪boundaryOperator χ z, w⟫_ℝ = ⟪weakPotential χ z, weakPotential χ w⟫_ℝ := by
  change ⟪cutoffCurl χ (weakPotential χ z), w⟫_ℝ = _
  exact (ContinuousLinearMap.adjoint_inner_right (cutoffCurl χ) (weakPotential χ z) w).symm

theorem boundaryOperator_positive (χ : Cutoff) (z : L2) :
    0 ≤ ⟪boundaryOperator χ z, z⟫_ℝ := by
  rw [boundaryOperator_pairing]
  exact real_inner_self_nonneg

theorem boundaryOperator_energy (χ : Cutoff) (z : L2) :
    ⟪boundaryOperator χ z, z⟫_ℝ = ‖weakPotential χ z‖ ^ 2 := by
  rw [boundaryOperator_pairing, real_inner_self_eq_norm_sq]

theorem boundaryOperator_norm_le (χ : Cutoff) :
    ‖boundaryOperator χ‖ ≤ cutoffBound χ ^ 2 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  change ‖cutoffCurl χ‖ * ‖(cutoffCurl χ).adjoint‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_mul (cutoffCurl_norm_le χ) (cutoffCurl_norm_le χ)
    (norm_nonneg (cutoffCurl χ)) (cutoffBound_nonneg χ)).trans_eq (sq (cutoffBound χ)).symm

/-- The actual test-level cutoff curl is solenoidal. -/
theorem testCurl_solenoidal (χ : Cutoff) (f : Test) :
    testCurl χ f ∈ solenoidalSpace := by
  have hs : ContDiff ℝ ∞ (fun x => χ.field x • (f : Space → Space) x) := χ.smooth.smul f.smooth
  exact curl_mem_solenoidal _ ((contDiff_piLp 2).mp hs) (testCurl_memLp χ f)

/-- Closedness of the ordinary solenoidal space preserves the curl constraint under completion. -/
theorem cutoffCurl_solenoidal (χ : Cutoff) (u : homogeneousSpace) :
    cutoffCurl χ u ∈ solenoidalSpace := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact EulerMeanSolenoidal.gradientSpace.isClosed_orthogonal.preimage (cutoffCurl χ).continuous
  · intro f
    rw [cutoffCurl_on_test]
    exact testCurl_solenoidal χ f

theorem boundaryOperator_solenoidal (χ : Cutoff) (z : L2) :
    boundaryOperator χ z ∈ solenoidalSpace :=
  cutoffCurl_solenoidal χ (weakPotential χ z)

/-- Fields supported in the cutoff's closed support, defined by actual L² restriction. -/
def supportedSpace (χ : Cutoff) : Submodule ℝ L2 :=
  (LpToLpRestrictCLM Space Space ℝ volume 2 (tsupport χ.field)ᶜ).ker

theorem supportedSpace_closed (χ : Cutoff) : IsClosed (supportedSpace χ : Set L2) :=
  (LpToLpRestrictCLM Space Space ℝ volume 2 (tsupport χ.field)ᶜ).isClosed_ker

theorem mem_supportedSpace_iff (χ : Cutoff) (z : L2) :
    z ∈ supportedSpace χ ↔
      (z : Space → Space) =ᵐ[volume.restrict (tsupport χ.field)ᶜ] 0 := by
  change LpToLpRestrictCLM Space Space ℝ volume 2 (tsupport χ.field)ᶜ z = 0 ↔ _
  constructor
  · intro h
    have ha := LpToLpRestrictCLM_coeFn (μ := (volume : Measure Space)) (p := 2)
      ℝ (tsupport χ.field)ᶜ z
    rw [h] at ha
    exact ha.symm.trans (Lp.coeFn_zero Space 2 _)
  · intro h
    apply Lp.ext
    exact (LpToLpRestrictCLM_coeFn ℝ (tsupport χ.field)ᶜ z).trans
      (h.trans (Lp.coeFn_zero Space 2 _).symm)

/-- Multiplication by the cutoff and then curl has no support outside the cutoff support. -/
theorem testCurl_supported (χ : Cutoff) (f : Test) : testCurl χ f ∈ supportedSpace χ := by
  rw [mem_supportedSpace_iff]
  have hs : tsupport (vectorCurl (fun x => χ.field x • (f : Space → Space) x)) ⊆
      tsupport χ.field := by
    apply tsupport_curl_subset _ _ (isClosed_tsupport χ.field)
    intro i
    exact tsupport_mul_subset_left
  filter_upwards [ae_restrict_of_ae (testCurl_ae χ f),
    ae_restrict_mem (isClosed_tsupport χ.field).measurableSet.compl] with x hx hm
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport (fun h => hm (hs h))

/-- Actual support is retained under homogeneous completion because L² restriction is continuous. -/
theorem cutoffCurl_supported (χ : Cutoff) (u : homogeneousSpace) :
    cutoffCurl χ u ∈ supportedSpace χ := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact (supportedSpace_closed χ).preimage (cutoffCurl χ).continuous
  · intro f
    rw [cutoffCurl_on_test]
    exact testCurl_supported χ f

theorem boundaryOperator_supported (χ : Cutoff) (z : L2) :
    boundaryOperator χ z ∈ supportedSpace χ :=
  cutoffCurl_supported χ (weakPotential χ z)

/-- The constructed mean boundary output vanishes almost everywhere outside the cutoff support. -/
theorem boundaryOperator_zero_off_support (χ : Cutoff) (z : L2) :
    (boundaryOperator χ z : Space → Space) =ᵐ[volume.restrict (tsupport χ.field)ᶜ] 0 :=
  (mem_supportedSpace_iff χ _).mp (boundaryOperator_supported χ z)

/-- Symmetry follows from the actual Hilbert-adjoint construction. -/
theorem boundaryOperator_symmetric (χ : Cutoff) (z w : L2) :
    ⟪boundaryOperator χ z, w⟫_ℝ = ⟪z, boundaryOperator χ w⟫_ℝ := by
  calc
    ⟪boundaryOperator χ z, w⟫_ℝ = ⟪weakPotential χ z, weakPotential χ w⟫_ℝ :=
      boundaryOperator_pairing χ z w
    _ = ⟪weakPotential χ w, weakPotential χ z⟫_ℝ := real_inner_comm _ _
    _ = ⟪boundaryOperator χ w, z⟫_ℝ := (boundaryOperator_pairing χ w z).symm
    _ = ⟪z, boundaryOperator χ w⟫_ℝ := real_inner_comm _ _

end EulerMeanBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine mixed cutoff Newtonian operators and their quantitative dependence on both cutoffs. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanGradientTest
open scoped ContDiff

@[ext] theorem Cutoff.ext {χ ψ : Cutoff} (h : χ.field = ψ.field) : χ = ψ := by
  cases χ
  cases ψ
  cases h
  rfl

def Cutoff.add (χ ψ : Cutoff) : Cutoff :=
  ⟨χ.field + ψ.field, χ.smooth.add ψ.smooth, χ.compact.add ψ.compact⟩

def Cutoff.scale (χ : Cutoff) (c : ℝ) : Cutoff :=
  ⟨c • χ.field, χ.smooth.const_smul c,
    χ.compact.comp_left (g := fun t : ℝ => c • t) (smul_zero c)⟩

def Cutoff.sub (χ ψ : Cutoff) : Cutoff :=
  ⟨χ.field - ψ.field, χ.smooth.sub ψ.smooth, χ.compact.sub ψ.compact⟩

def Cutoff.translate (χ : Cutoff) (a : Space) : Cutoff :=
  ⟨fun x => χ.field (x+a), χ.smooth.comp (contDiff_id.add contDiff_const),
    χ.compact.comp_homeomorph (Homeomorph.addRight a)⟩

def Cutoff.derivative (χ : Cutoff) (i : Fin 3) : Cutoff :=
  ⟨partialDerivative χ.field i, contDiff_partialDerivative χ.field χ.smooth i,
    χ.compact.fderiv_apply ℝ (EuclideanSpace.single i 1)⟩

theorem testCurl_cutoff_add (χ ψ : Cutoff) (f : Test) :
    testCurl (χ.add ψ) f = testCurl χ f + testCurl ψ f := by
  apply Lp.ext
  filter_upwards [testCurl_ae (χ.add ψ) f, testCurl_ae χ f, testCurl_ae ψ f,
    Lp.coeFn_add (testCurl χ f) (testCurl ψ f)] with x hsum hχ hψ ha
  rw [hsum, ha]
  simp only [Pi.add_apply]
  rw [hχ, hψ]
  have heq : (fun y => (χ.add ψ).field y • (f : Space → Space) y) =
      (fun y => χ.field y • (f : Space → Space) y) +
        (fun y => ψ.field y • (f : Space → Space) y) := by
    funext y
    exact add_smul _ _ _
  rw [heq]
  exact congrFun (vectorCurl_add (fun y => χ.field y • (f : Space → Space) y)
    (fun y => ψ.field y • (f : Space → Space) y)
    ((χ.smooth.smul f.smooth).differentiable (by simp))
    ((ψ.smooth.smul f.smooth).differentiable (by simp))) x

theorem testCurl_cutoff_scale (χ : Cutoff) (c : ℝ) (f : Test) :
    testCurl (χ.scale c) f = c • testCurl χ f := by
  apply Lp.ext
  filter_upwards [testCurl_ae (χ.scale c) f, testCurl_ae χ f,
    Lp.coeFn_smul c (testCurl χ f)] with x hscale hχ hs
  rw [hscale, hs]
  simp only [Pi.smul_apply]
  rw [hχ]
  have heq : (fun y => (χ.scale c).field y • (f : Space → Space) y) =
      c • (fun y => χ.field y • (f : Space → Space) y) := by
    funext y
    exact smul_assoc c (χ.field y) ((f : Space → Space) y)
  rw [heq]
  exact congrFun (vectorCurl_smul c (fun y => χ.field y • (f : Space → Space) y)
    ((χ.smooth.smul f.smooth).differentiable (by simp))) x

theorem cutoffCurl_add (χ ψ : Cutoff) :
    cutoffCurl (χ.add ψ) = cutoffCurl χ + cutoffCurl ψ := by
  apply ContinuousLinearMap.ext
  intro u
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq (cutoffCurl (χ.add ψ)).continuous
      ((cutoffCurl χ).continuous.add (cutoffCurl ψ).continuous)
  · intro f
    change cutoffCurl (χ.add ψ) (homogeneousGradient f) =
      cutoffCurl χ (homogeneousGradient f) + cutoffCurl ψ (homogeneousGradient f)
    rw [cutoffCurl_on_test, cutoffCurl_on_test, cutoffCurl_on_test]
    exact testCurl_cutoff_add χ ψ f

theorem cutoffCurl_scale (χ : Cutoff) (c : ℝ) :
    cutoffCurl (χ.scale c) = c • cutoffCurl χ := by
  apply ContinuousLinearMap.ext
  intro u
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq (cutoffCurl (χ.scale c)).continuous
      ((cutoffCurl χ).continuous.const_smul c)
  · intro f
    change cutoffCurl (χ.scale c) (homogeneousGradient f) =
      c • cutoffCurl χ (homogeneousGradient f)
    rw [cutoffCurl_on_test, cutoffCurl_on_test]
    exact testCurl_cutoff_scale χ c f

theorem cutoffCurl_sub (χ ψ : Cutoff) :
    cutoffCurl (χ.sub ψ) = cutoffCurl χ - cutoffCurl ψ := by
  have heq : χ.sub ψ = χ.add (ψ.scale (-1)) := by
    apply Cutoff.ext
    ext x
    simp [Cutoff.sub, Cutoff.add, Cutoff.scale, sub_eq_add_neg]
  rw [heq, cutoffCurl_add, cutoffCurl_scale]
  apply ContinuousLinearMap.ext
  intro u
  change cutoffCurl χ u + (-1 : ℝ) • cutoffCurl ψ u = cutoffCurl χ u - cutoffCurl ψ u
  rw [neg_one_smul ℝ, sub_eq_add_neg]

theorem weakPotential_add (χ ψ : Cutoff) :
    weakPotential (χ.add ψ) = weakPotential χ + weakPotential ψ := by
  simp only [weakPotential, cutoffCurl_add, map_add]

theorem weakPotential_scale (χ : Cutoff) (c : ℝ) :
    weakPotential (χ.scale c) = c • weakPotential χ := by
  simp only [weakPotential, cutoffCurl_scale, map_smul]

theorem weakPotential_sub (χ ψ : Cutoff) :
    weakPotential (χ.sub ψ) = weakPotential χ - weakPotential ψ := by
  have heq : χ.sub ψ = χ.add (ψ.scale (-1)) := by
    apply Cutoff.ext
    ext x
    simp [Cutoff.sub, Cutoff.add, Cutoff.scale, sub_eq_add_neg]
  rw [heq, weakPotential_add, weakPotential_scale]
  apply ContinuousLinearMap.ext
  intro z
  change weakPotential χ z + (-1 : ℝ) • weakPotential ψ z = weakPotential χ z - weakPotential ψ z
  rw [neg_one_smul ℝ, sub_eq_add_neg]

/-- The literal weak `curl χ (-Δ)⁻¹ ψ curl` operator. -/
def mixedBoundaryOperator (χ ψ : Cutoff) : L2 →L[ℝ] L2 :=
  (cutoffCurl χ).comp (weakPotential ψ)

theorem mixedBoundaryOperator_diagonal (χ : Cutoff) :
    mixedBoundaryOperator χ χ = boundaryOperator χ := rfl

theorem mixedBoundaryOperator_norm_le (χ ψ : Cutoff) :
    ‖mixedBoundaryOperator χ ψ‖ ≤ cutoffBound χ * cutoffBound ψ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  change ‖cutoffCurl χ‖ * ‖(cutoffCurl ψ).adjoint‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul (cutoffCurl_norm_le χ) (cutoffCurl_norm_le ψ)
    (norm_nonneg (cutoffCurl ψ)) (cutoffBound_nonneg χ)

theorem mixedBoundaryOperator_pairing (χ ψ : Cutoff) (u v : L2) :
    ⟪mixedBoundaryOperator χ ψ u, v⟫_ℝ = ⟪weakPotential ψ u, weakPotential χ v⟫_ℝ :=
  (ContinuousLinearMap.adjoint_inner_right (cutoffCurl χ) (weakPotential ψ u) v).symm

theorem mixedBoundaryOperator_adjoint (χ ψ : Cutoff) :
    (mixedBoundaryOperator χ ψ).adjoint = mixedBoundaryOperator ψ χ := by
  simp only [mixedBoundaryOperator, weakPotential, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem mixedBoundaryOperator_solenoidal (χ ψ : Cutoff) (u : L2) :
    mixedBoundaryOperator χ ψ u ∈ solenoidalSpace := cutoffCurl_solenoidal χ (weakPotential ψ u)

theorem mixedBoundaryOperator_supported (χ ψ : Cutoff) (u : L2) :
    mixedBoundaryOperator χ ψ u ∈ supportedSpace χ := cutoffCurl_supported χ (weakPotential ψ u)

theorem mixedBoundaryOperator_add_left (χ ψ ρ : Cutoff) :
    mixedBoundaryOperator (χ.add ψ) ρ = mixedBoundaryOperator χ ρ + mixedBoundaryOperator ψ ρ := by
  simp only [mixedBoundaryOperator, cutoffCurl_add, ContinuousLinearMap.add_comp]

theorem mixedBoundaryOperator_add_right (χ ψ ρ : Cutoff) :
    mixedBoundaryOperator χ (ψ.add ρ) = mixedBoundaryOperator χ ψ + mixedBoundaryOperator χ ρ := by
  simp only [mixedBoundaryOperator, weakPotential_add, ContinuousLinearMap.comp_add]

theorem mixedBoundaryOperator_scale_left (χ ψ : Cutoff) (c : ℝ) :
    mixedBoundaryOperator (χ.scale c) ψ = c • mixedBoundaryOperator χ ψ := by
  simp only [mixedBoundaryOperator, cutoffCurl_scale, ContinuousLinearMap.smul_comp]

theorem mixedBoundaryOperator_scale_right (χ ψ : Cutoff) (c : ℝ) :
    mixedBoundaryOperator χ (ψ.scale c) = c • mixedBoundaryOperator χ ψ := by
  simp only [mixedBoundaryOperator, weakPotential_scale, ContinuousLinearMap.comp_smul]

theorem mixedBoundaryOperator_sub_left (χ ψ ρ : Cutoff) :
    mixedBoundaryOperator (χ.sub ψ) ρ = mixedBoundaryOperator χ ρ - mixedBoundaryOperator ψ ρ := by
  simp only [mixedBoundaryOperator, cutoffCurl_sub, ContinuousLinearMap.sub_comp]

theorem mixedBoundaryOperator_sub_right (χ ψ ρ : Cutoff) :
    mixedBoundaryOperator χ (ψ.sub ρ) = mixedBoundaryOperator χ ψ - mixedBoundaryOperator χ ρ := by
  simp only [mixedBoundaryOperator, weakPotential_sub, ContinuousLinearMap.comp_sub]

/-- The two actual coefficient differences are split between the two cutoff positions. -/
theorem mixedBoundaryOperator_difference (χ₁ χ₀ ψ₁ ψ₀ : Cutoff) :
    mixedBoundaryOperator χ₁ ψ₁ - mixedBoundaryOperator χ₀ ψ₀ =
      mixedBoundaryOperator (χ₁.sub χ₀) ψ₁ + mixedBoundaryOperator χ₀ (ψ₁.sub ψ₀) := by
  rw [mixedBoundaryOperator_sub_left, mixedBoundaryOperator_sub_right]
  abel

theorem mixedBoundaryOperator_difference_norm_le (χ₁ χ₀ ψ₁ ψ₀ : Cutoff) :
    ‖mixedBoundaryOperator χ₁ ψ₁ - mixedBoundaryOperator χ₀ ψ₀‖ ≤
      cutoffBound (χ₁.sub χ₀) * cutoffBound ψ₁ + cutoffBound χ₀ * cutoffBound (ψ₁.sub ψ₀) := by
  rw [mixedBoundaryOperator_difference]
  exact (norm_add_le _ _).trans (add_le_add (mixedBoundaryOperator_norm_le _ _)
    (mixedBoundaryOperator_norm_le _ _))

end EulerMeanBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual translation action on homogeneous gradients and localized Newtonian operators. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanGradientTest
open scoped ContDiff

def l2TranslationEquiv (a : Space) : L2 ≃ₗᵢ[ℝ] L2 :=
  LinearIsometryEquiv.ofSurjective (translation a) (fun u =>
    ⟨translation (-a) u, by rw [translation_add, add_neg_cancel, translation_zero]⟩)

theorem l2TranslationEquiv_apply (a : Space) (u : L2) : l2TranslationEquiv a u = translation a u := rfl

def gradientTranslation (a : Space) : GradientTensor ≃ₗᵢ[ℝ] GradientTensor :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin 3 => l2TranslationEquiv a)

theorem gradientTranslation_apply (a : Space) (G : GradientTensor) (i : Fin 3) :
    gradientTranslation a G i = translation a (G i) := rfl

theorem gradientTranslation_add (a b : Space) (G : GradientTensor) :
    gradientTranslation a (gradientTranslation b G) = gradientTranslation (a+b) G := by
  ext i : 1
  exact translation_add a b (G i)

theorem gradientTranslation_zero (G : GradientTensor) : gradientTranslation 0 G = G := by
  ext i : 1
  exact translation_zero (G i)

def translatedTest (a : Space) (f : Test) : Test :=
  ⟨fun x => (f : Space → Space) (x+a), f.smooth.comp (contDiff_id.add contDiff_const),
    f.compact.comp_homeomorph (Homeomorph.addRight a)⟩

theorem testGradient_translated (a : Space) (f : Test) :
    EulerMeanGradientTest.testGradient (translatedTest a f) =
      gradientTranslation a (EulerMeanGradientTest.testGradient f) := by
  ext i : 1
  change derivativeColumn (translatedTest a f) i = translation a (derivativeColumn f i)
  apply Lp.ext
  filter_upwards [derivativeColumn_ae (translatedTest a f) i,
    translation_ae a (derivativeColumn f i),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
      (derivativeColumn_ae f i)] with x ht ha hf
  rw [ht, ha, hf]
  change fderiv ℝ (fun y => (f : Space → Space) (y+a)) x _ = _
  rw [fderiv_comp_add_right]

theorem gradientTranslation_homogeneous (a : Space) (u : homogeneousSpace) :
    gradientTranslation a (u : GradientTensor) ∈ homogeneousSpace := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact EulerMeanGradientTest.testGradient.range.isClosed_topologicalClosure.preimage
      ((gradientTranslation a).continuous.comp continuous_subtype_val)
  · intro f
    change gradientTranslation a (EulerMeanGradientTest.testGradient f) ∈ homogeneousSpace
    rw [← testGradient_translated]
    exact EulerMeanGradientTest.testGradient.range.le_topologicalClosure
      (LinearMap.mem_range_self _ _)

def homogeneousTranslation (a : Space) : homogeneousSpace →ₗᵢ[ℝ] homogeneousSpace where
  toFun u := ⟨gradientTranslation a (u : GradientTensor), gradientTranslation_homogeneous a u⟩
  map_add' u v := by apply Subtype.ext; exact map_add (gradientTranslation a) _ _
  map_smul' c u := by apply Subtype.ext; exact map_smul (gradientTranslation a) c _
  norm_map' u := (gradientTranslation a).norm_map (u : GradientTensor)

theorem homogeneousTranslation_coe (a : Space) (u : homogeneousSpace) :
    (homogeneousTranslation a u : GradientTensor) = gradientTranslation a (u : GradientTensor) := rfl

theorem homogeneousTranslation_add (a b : Space) (u : homogeneousSpace) :
    homogeneousTranslation a (homogeneousTranslation b u) = homogeneousTranslation (a+b) u := by
  apply Subtype.ext
  exact gradientTranslation_add a b (u : GradientTensor)

theorem homogeneousTranslation_zero (u : homogeneousSpace) : homogeneousTranslation 0 u = u := by
  apply Subtype.ext
  exact gradientTranslation_zero (u : GradientTensor)

theorem homogeneousTranslation_test (a : Space) (f : Test) :
    homogeneousTranslation a (homogeneousGradient f) = homogeneousGradient (translatedTest a f) := by
  apply Subtype.ext
  exact (testGradient_translated a f).symm

theorem homogeneousTranslation_inner_shift (a : Space) (u v : homogeneousSpace) :
    ⟪homogeneousTranslation a u, v⟫_ℝ = ⟪u, homogeneousTranslation (-a) v⟫_ℝ := by
  calc
    _ = ⟪homogeneousTranslation a u,
        homogeneousTranslation a (homogeneousTranslation (-a) v)⟫_ℝ := by
      rw [homogeneousTranslation_add, add_neg_cancel, homogeneousTranslation_zero]
    _ = _ := (homogeneousTranslation a).inner_map_map _ _

theorem vectorCurl_translated (a : Space) (f : Space → Space) (x : Space) :
    vectorCurl (fun y => f (y+a)) x = vectorCurl f (x+a) := by
  ext i
  simp only [vectorCurl, curl_apply, partialDerivative]
  have h₁ := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => f y (i+2)) (x := x) a
  have h₂ := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => f y (i+1)) (x := x) a
  rw [h₁, h₂]

theorem testCurl_translated (a : Space) (χ : Cutoff) (f : Test) :
    translation a (testCurl χ f) = testCurl (χ.translate a) (translatedTest a f) := by
  apply Lp.ext
  filter_upwards [translation_ae a (testCurl χ f),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
      (testCurl_ae χ f), testCurl_ae (χ.translate a) (translatedTest a f)] with x ha hχ ht
  rw [ha, hχ, ht]
  exact (vectorCurl_translated a (fun y => χ.field y • (f : Space → Space) y) x).symm

/-- Translating the output translates both the cutoff and the homogeneous potential. -/
theorem cutoffCurl_translation (a : Space) (χ : Cutoff) (u : homogeneousSpace) :
    translation a (cutoffCurl χ u) = cutoffCurl (χ.translate a) (homogeneousTranslation a u) := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq ((translation a).continuous.comp (cutoffCurl χ).continuous)
      ((cutoffCurl (χ.translate a)).continuous.comp (homogeneousTranslation a).continuous)
  · intro f
    rw [homogeneousTranslation_test, cutoffCurl_on_test, cutoffCurl_on_test]
    exact testCurl_translated a χ f

/-- The actual weak inverse respects spatial translation of its cutoff and forcing. -/
theorem weakPotential_translation (a : Space) (χ : Cutoff) (z : L2) :
    homogeneousTranslation a (weakPotential χ z) = weakPotential (χ.translate a) (translation a z) := by
  apply ext_inner_right ℝ
  intro v
  calc
    _ = ⟪weakPotential χ z, homogeneousTranslation (-a) v⟫_ℝ :=
      homogeneousTranslation_inner_shift a _ _
    _ = ⟪z, cutoffCurl χ (homogeneousTranslation (-a) v)⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left (cutoffCurl χ) _ z
    _ = ⟪translation a z, translation a (cutoffCurl χ (homogeneousTranslation (-a) v))⟫_ℝ :=
      ((translation a).inner_map_map _ _).symm
    _ = ⟪translation a z, cutoffCurl (χ.translate a) v⟫_ℝ := by
      rw [cutoffCurl_translation, homogeneousTranslation_add, add_neg_cancel, homogeneousTranslation_zero]
    _ = _ := (ContinuousLinearMap.adjoint_inner_left (cutoffCurl (χ.translate a)) v _).symm

theorem mixedBoundaryOperator_translation (a : Space) (χ ψ : Cutoff) (z : L2) :
    translation a (mixedBoundaryOperator χ ψ z) =
      mixedBoundaryOperator (χ.translate a) (ψ.translate a) (translation a z) := by
  change translation a (cutoffCurl χ (weakPotential ψ z)) =
    cutoffCurl (χ.translate a) (weakPotential (ψ.translate a) (translation a z))
  rw [cutoffCurl_translation, weakPotential_translation]

/-- The genuine spatial translation commutator on ordinary L². -/
def translationCommutator (a : Space) (A : L2 →L[ℝ] L2) : L2 →L[ℝ] L2 :=
  (translation a).toContinuousLinearMap.comp A - A.comp (translation a).toContinuousLinearMap

/-- Both cutoff positions, and only those positions, contribute to the spatial commutator. -/
theorem mixedBoundaryOperator_translationCommutator (a : Space) (χ ψ : Cutoff) :
    translationCommutator a (mixedBoundaryOperator χ ψ) =
      (mixedBoundaryOperator ((χ.translate a).sub χ) (ψ.translate a) +
        mixedBoundaryOperator χ ((ψ.translate a).sub ψ)).comp (translation a).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro z
  change translation a (mixedBoundaryOperator χ ψ z) - mixedBoundaryOperator χ ψ (translation a z) =
    mixedBoundaryOperator ((χ.translate a).sub χ) (ψ.translate a) (translation a z) +
      mixedBoundaryOperator χ ((ψ.translate a).sub ψ) (translation a z)
  rw [mixedBoundaryOperator_translation]
  exact congrArg (fun A : L2 →L[ℝ] L2 => A (translation a z))
    (mixedBoundaryOperator_difference (χ.translate a) χ (ψ.translate a) ψ)

theorem mixedBoundaryOperator_translationCommutator_norm_le (a : Space) (χ ψ : Cutoff) :
    ‖translationCommutator a (mixedBoundaryOperator χ ψ)‖ ≤
      cutoffBound ((χ.translate a).sub χ) * cutoffBound (ψ.translate a) +
        cutoffBound χ * cutoffBound ((ψ.translate a).sub ψ) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (mul_nonneg (cutoffBound_nonneg _) (cutoffBound_nonneg _))
      (mul_nonneg (cutoffBound_nonneg _) (cutoffBound_nonneg _)))
  intro z
  change ‖translation a (mixedBoundaryOperator χ ψ z) - mixedBoundaryOperator χ ψ (translation a z)‖ ≤ _
  rw [mixedBoundaryOperator_translation]
  change ‖(mixedBoundaryOperator (χ.translate a) (ψ.translate a) -
    mixedBoundaryOperator χ ψ) (translation a z)‖ ≤ _
  calc
    _ ≤ ‖mixedBoundaryOperator (χ.translate a) (ψ.translate a) -
        mixedBoundaryOperator χ ψ‖ * ‖translation a z‖ :=
      (mixedBoundaryOperator (χ.translate a) (ψ.translate a) - mixedBoundaryOperator χ ψ).le_opNorm _
    _ ≤ _ := by
      rw [(translation a).norm_map]
      exact mul_le_mul_of_nonneg_right
        (mixedBoundaryOperator_difference_norm_le (χ.translate a) χ (ψ.translate a) ψ) (norm_nonneg z)

end EulerMeanBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact spatial difference-quotient commutators with the actual mixed boundary operator. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanGradientTest
  EulerMeanCutoffCurl
open scoped ENNReal

theorem lpNorm_translated {E : Type*} [NormedAddCommGroup E]
    (f : Space → E) (hf : Continuous f) (a : Space) (p : ℝ≥0∞) :
    lpNorm (fun x => f (x+a)) p volume = lpNorm f p volume := by
  have hm := measurePreserving_add_right (volume : Measure Space) a
  have hfc : AEStronglyMeasurable (fun x => f (x+a)) volume :=
    hf.aestronglyMeasurable.comp_measurePreserving hm
  rw [← toReal_eLpNorm hfc, ← toReal_eLpNorm hf.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hm)

theorem cutoffBound_translate (χ : Cutoff) (a : Space) :
    cutoffBound (χ.translate a) = cutoffBound χ := by
  have hgrad : gradient (χ.translate a).field = fun x => gradient χ.field (x+a) :=
    funext fun x => gradient_translated a χ.field x
  unfold cutoffBound
  rw [hgrad]
  change 3 * cutoffCurlConstant *
    (lpNorm (fun x => χ.field (x+a)) ∞ volume + lpNorm (fun x => gradient χ.field (x+a)) 3 volume) = _
  rw [lpNorm_translated χ.field χ.smooth.continuous,
    lpNorm_translated (gradient χ.field) (contDiff_gradient χ.smooth).continuous]

/-- The genuine directional spatial difference quotient, defined also at h = 0. -/
def spatialDifference (a : Space) (h : ℝ) : L2 →L[ℝ] L2 :=
  h⁻¹ • ((translation (h • a)).toContinuousLinearMap - ContinuousLinearMap.id ℝ L2)

theorem spatialDifference_apply (a : Space) (h : ℝ) (z : L2) :
    spatialDifference a h z = h⁻¹ • (translation (h • a) z - z) := rfl

def Cutoff.differenceQuotient (χ : Cutoff) (a : Space) (h : ℝ) : Cutoff :=
  ((χ.translate (h • a)).sub χ).scale h⁻¹

theorem Cutoff.differenceQuotient_field (χ : Cutoff) (a : Space) (h : ℝ) (x : Space) :
    (χ.differenceQuotient a h).field x = h⁻¹ * (χ.field (x + h • a) - χ.field x) := rfl

theorem spatialDifference_commutator (a : Space) (h : ℝ) (A : L2 →L[ℝ] L2) :
    (spatialDifference a h).comp A - A.comp (spatialDifference a h) =
      h⁻¹ • translationCommutator (h • a) A := by
  unfold spatialDifference translationCommutator
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, smul_sub]
  abel

/-- Exact two-position derivative splitting for an actual spatial difference quotient. -/
theorem mixedBoundaryOperator_differenceCommutator (a : Space) (h : ℝ) (χ ψ : Cutoff) :
    (spatialDifference a h).comp (mixedBoundaryOperator χ ψ) -
        (mixedBoundaryOperator χ ψ).comp (spatialDifference a h) =
      (mixedBoundaryOperator (χ.differenceQuotient a h) (ψ.translate (h • a)) +
        mixedBoundaryOperator χ (ψ.differenceQuotient a h)).comp
          (translation (h • a)).toContinuousLinearMap := by
  rw [spatialDifference_commutator, mixedBoundaryOperator_translationCommutator]
  unfold Cutoff.differenceQuotient
  rw [mixedBoundaryOperator_scale_left, mixedBoundaryOperator_scale_right]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, smul_add]

/-- The commutator is bounded by the actual two cutoff difference quotients. -/
theorem mixedBoundaryOperator_differenceCommutator_norm_le
    (a : Space) (h : ℝ) (χ ψ : Cutoff) :
    ‖(spatialDifference a h).comp (mixedBoundaryOperator χ ψ) -
        (mixedBoundaryOperator χ ψ).comp (spatialDifference a h)‖ ≤
      cutoffBound (χ.differenceQuotient a h) * cutoffBound (ψ.translate (h • a)) +
        cutoffBound χ * cutoffBound (ψ.differenceQuotient a h) := by
  rw [mixedBoundaryOperator_differenceCommutator]
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (mul_nonneg (cutoffBound_nonneg _) (cutoffBound_nonneg _))
      (mul_nonneg (cutoffBound_nonneg _) (cutoffBound_nonneg _)))
  intro z
  change ‖mixedBoundaryOperator (χ.differenceQuotient a h) (ψ.translate (h • a))
      (translation (h • a) z) + mixedBoundaryOperator χ (ψ.differenceQuotient a h)
        (translation (h • a) z)‖ ≤ _
  calc
    _ ≤ ‖mixedBoundaryOperator (χ.differenceQuotient a h) (ψ.translate (h • a))
          (translation (h • a) z)‖ +
        ‖mixedBoundaryOperator χ (ψ.differenceQuotient a h) (translation (h • a) z)‖ :=
      norm_add_le _ _
    _ ≤ (cutoffBound (χ.differenceQuotient a h) * cutoffBound (ψ.translate (h • a))) *
          ‖translation (h • a) z‖ +
        (cutoffBound χ * cutoffBound (ψ.differenceQuotient a h)) * ‖translation (h • a) z‖ := by
      apply add_le_add
      · exact ((mixedBoundaryOperator _ _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (mixedBoundaryOperator_norm_le _ _) (norm_nonneg _))
      · exact ((mixedBoundaryOperator _ _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (mixedBoundaryOperator_norm_le _ _) (norm_nonneg _))
    _ = _ := by
      rw [(translation (h • a)).norm_map]
      ring

theorem mixedBoundaryOperator_differenceCommutator_norm_le_invariant
    (a : Space) (h : ℝ) (χ ψ : Cutoff) :
    ‖(spatialDifference a h).comp (mixedBoundaryOperator χ ψ) -
        (mixedBoundaryOperator χ ψ).comp (spatialDifference a h)‖ ≤
      cutoffBound (χ.differenceQuotient a h) * cutoffBound ψ +
        cutoffBound χ * cutoffBound (ψ.differenceQuotient a h) := by
  simpa only [cutoffBound_translate] using mixedBoundaryOperator_differenceCommutator_norm_le a h χ ψ

end EulerMeanBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniform bounds for actual cutoff difference quotients from classical derivative bounds. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanCutoffCurl
open scoped ContDiff ENNReal

/-- A support-volume bound, derived from the genuine Lp seminorm. -/
theorem lpNorm_le_bound_volume {E : Type*} [NormedAddCommGroup E]
    (f : Space → E) (hf : AEStronglyMeasurable f volume) (K : Set Space)
    (hK : volume K ≠ (∞ : ℝ≥0∞)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖f x‖ ≤ C) (hzero : ∀ x ∉ K, f x = 0) (p : ℝ≥0∞) :
    lpNorm f p volume ≤ C * (volume K).toReal ^ (1 / p.toReal) := by
  have he : eLpNorm f p volume ≤ ENNReal.ofReal C * volume K ^ (1 / p.toReal) := by
    calc
      _ ≤ eLpNorm (K.indicator (fun _ : Space => C)) p volume := by
        apply eLpNorm_mono
        intro x
        by_cases hx : x ∈ K
        · simpa only [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hC] using hbound x
        · simp only [Set.indicator_of_notMem hx, hzero x hx, norm_zero, le_refl]
      _ ≤ _ := by
        simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC] using
          (eLpNorm_indicator_const_le (μ := (volume : Measure Space)) (s := K) C p)
  have hfinite : ENNReal.ofReal C * volume K ^ (1 / p.toReal) ≠ (∞ : ℝ≥0∞) := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK)
  have H := ENNReal.toReal_mono hfinite he
  simpa only [toReal_eLpNorm hf, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_rpow] using H

/-- The classical mean value inequality bounds a directional difference quotient uniformly. -/
theorem norm_differenceQuotient_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (hf : Differentiable ℝ f) (M : ℝ) (hM : 0 ≤ M)
    (hDf : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (a : Space) (h : ℝ) (x : Space) :
    ‖h⁻¹ • (f (x + h • a) - f x)‖ ≤ M * ‖a‖ := by
  by_cases hh : h = 0
  · simp only [hh, inv_zero, zero_smul, norm_zero]
    exact mul_nonneg hM (norm_nonneg a)
  have H := Convex.norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f) (s := Set.univ) (C := M) (x := x) (y := x+h•a)
    (fun y _ => hf y) (fun y _ => hDf y) (convex_univ : Convex ℝ (Set.univ : Set Space))
    (Set.mem_univ x) (Set.mem_univ (x+h•a))
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at H
  rw [norm_smul, norm_inv, Real.norm_eq_abs]
  calc
    _ ≤ |h|⁻¹ * (M * (|h| * ‖a‖)) := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (abs_nonneg h))
    _ = M * ‖a‖ := by
      field_simp [abs_ne_zero.mpr hh]

theorem differenceQuotient_fderiv (χ : Cutoff) (a : Space) (h : ℝ) (x : Space) :
    fderiv ℝ (χ.differenceQuotient a h).field x =
      h⁻¹ • (fderiv ℝ χ.field (x+h•a) - fderiv ℝ χ.field x) := by
  change fderiv ℝ (h⁻¹ • ((χ.translate (h•a)).field - χ.field)) x = _
  rw [fderiv_const_smul (f := (χ.translate (h•a)).field - χ.field)
      (((χ.translate (h•a)).smooth.sub χ.smooth).differentiable (by simp) x) h⁻¹,
    fderiv_sub (f := (χ.translate (h•a)).field) (g := χ.field)
      ((χ.translate (h•a)).smooth.differentiable (by simp) x)
      (χ.smooth.differentiable (by simp) x)]
  change h⁻¹ • (fderiv ℝ (fun y => χ.field (y+h•a)) x - fderiv ℝ χ.field x) = _
  rw [fderiv_comp_add_right]

theorem differenceQuotient_support (χ : Cutoff) (R : ℝ)
    (hsupport : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    (a : Space) (h : ℝ) (hstep : ‖h • a‖ ≤ 1) :
    tsupport (χ.differenceQuotient a h).field ⊆ Metric.closedBall (0 : Space) (R+1) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  have hxlarge : R+1 < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
  have hxout : x ∉ tsupport χ.field := by
    intro ht
    have ht' := hsupport ht
    simp only [Metric.mem_closedBall, dist_zero_right] at ht'
    linarith
  have hyout : x+h•a ∉ tsupport χ.field := by
    intro ht
    have ht' := hsupport ht
    simp only [Metric.mem_closedBall, dist_zero_right] at ht'
    have htriangle := norm_sub_le (x+h•a) (h•a)
    rw [add_sub_cancel_right] at htriangle
    linarith
  have hzero : (χ.differenceQuotient a h).field x = 0 := by
    rw [Cutoff.differenceQuotient_field, image_eq_zero_of_notMem_tsupport hxout,
      image_eq_zero_of_notMem_tsupport hyout, sub_self, mul_zero]
  exact hx hzero

def cutoffDifferenceConstant (R M₁ M₂ : ℝ) : ℝ :=
  3 * cutoffCurlConstant *
    (M₁ + M₂ * (volume (Metric.closedBall (0 : Space) (R+1))).toReal ^ (1/3 : ℝ))

/-- A bound independent of the difference step; the only data are genuine derivative bounds. -/
theorem cutoffBound_differenceQuotient (χ : Cutoff) (R M₁ M₂ : ℝ)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hsupport : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    (hD₁ : ∀ x, ‖fderiv ℝ χ.field x‖ ≤ M₁)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ χ.field) x‖ ≤ M₂)
    (a : Space) (h : ℝ) (hstep : ‖h • a‖ ≤ 1) :
    cutoffBound (χ.differenceQuotient a h) ≤ cutoffDifferenceConstant R M₁ M₂ * ‖a‖ := by
  let K := Metric.closedBall (0 : Space) (R+1)
  have hK : volume K ≠ (∞ : ℝ≥0∞) := (isCompact_closedBall (0 : Space) (R+1)).measure_ne_top
  have hs : tsupport (χ.differenceQuotient a h).field ⊆ K :=
    differenceQuotient_support χ R hsupport a h hstep
  have hz : ∀ x ∉ K, (χ.differenceQuotient a h).field x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
  have hdz : ∀ x ∉ K, fderiv ℝ (χ.differenceQuotient a h).field x = 0 :=
    fun x hx => fderiv_of_notMem_tsupport ℝ (fun ht => hx (hs ht))
  have hb (x : Space) : ‖(χ.differenceQuotient a h).field x‖ ≤ M₁ * ‖a‖ :=
    norm_differenceQuotient_le χ.field (χ.smooth.differentiable (by simp)) M₁ hM₁ hD₁ a h x
  have hdb (x : Space) : ‖fderiv ℝ (χ.differenceQuotient a h).field x‖ ≤ M₂ * ‖a‖ := by
    rw [differenceQuotient_fderiv]
    exact norm_differenceQuotient_le (fderiv ℝ χ.field)
      ((χ.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) M₂ hM₂ hD₂ a h x
  have h₀ := lpNorm_le_bound_volume (χ.differenceQuotient a h).field
    (χ.differenceQuotient a h).smooth.continuous.aestronglyMeasurable K hK
    (M₁ * ‖a‖) (mul_nonneg hM₁ (norm_nonneg a)) hb hz (∞ : ℝ≥0∞)
  simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_one] at h₀
  have h₁ := lpNorm_le_bound_volume (fderiv ℝ (χ.differenceQuotient a h).field)
    (((χ.differenceQuotient a h).smooth.fderiv_right (m := ∞) (by simp)).continuous.aestronglyMeasurable)
    K hK (M₂ * ‖a‖) (mul_nonneg hM₂ (norm_nonneg a)) hdb hdz 3
  norm_num only [ENNReal.toReal_ofNat] at h₁
  unfold cutoffBound
  rw [lpNorm_gradient_eq_fderiv _ (χ.differenceQuotient a h).smooth]
  calc
    _ ≤ 3 * cutoffCurlConstant *
        (M₁ * ‖a‖ + (M₂ * ‖a‖) * (volume K).toReal ^ (1/3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₀ h₁)
        (mul_nonneg (by norm_num) cutoffCurlConstant_pos.le)
    _ = cutoffDifferenceConstant R M₁ M₂ * ‖a‖ := by
      unfold cutoffDifferenceConstant K
      ring

theorem cutoffDifferenceConstant_nonneg (R M₁ M₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    0 ≤ cutoffDifferenceConstant R M₁ M₂ := by
  unfold cutoffDifferenceConstant
  exact mul_nonneg (mul_nonneg (by norm_num) cutoffCurlConstant_pos.le)
    (add_nonneg hM₁ (mul_nonneg hM₂ (Real.rpow_nonneg ENNReal.toReal_nonneg _)))

end EulerMeanBoundary
end
end EulerChunkUnit


