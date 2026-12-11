-- Prove2me | Definitions.hex_0d.hex_68.Def_EulerChunk3641_011bb
-- name    : EulerChunk3641_011bb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:39:58.234423+00:00
-- url     : https://prove2.me/theorems/0d68f419-13c9-57dd-a2dd-1c3099ce5e98
-- title:
--   Euler chunk 011bb
-- statement:
--   Euler chunk 011bb, the next block in the Euler comparator theory, following the established staged handoff under handoffs/euler. Formalization note: staged handoff, sandbox lake build OK wall 15.6s (imports narrowed 55->19, predecessor only); the chunk imports its declared predecessor Def_EulerChunk3641_011ba.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/011bb/chunk_011bb.lean (gate run123).

import Definitions.hex_c1.hex_af.Def_EulerChunk3641_011ba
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

/-! The L² derivative-field construction is a contraction between the actual Banach spaces. -/

noncomputable section


namespace EulerLpDerivative

open MeasureTheory

variable {X P V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure X)

def bundlingLinear : Lp (P →L[ℝ] V) 2 μ →ₗ[ℝ] (P →L[ℝ] Lp V 2 μ) where
  toFun := derivativeMap μ
  map_add' D E := by
    apply ContinuousLinearMap.ext
    intro a
    exact ((ContinuousLinearMap.apply ℝ V a).compLpL 2 μ).map_add D E
  map_smul' c D := by
    apply ContinuousLinearMap.ext
    intro a
    exact ((ContinuousLinearMap.apply ℝ V a).compLpL 2 μ).map_smul c D

def derivativeBundling : Lp (P →L[ℝ] V) 2 μ →L[ℝ] (P →L[ℝ] Lp V 2 μ) where
  toLinearMap := bundlingLinear μ
  cont := AddMonoidHomClass.continuous_of_bound (bundlingLinear (P := P) (V := V) μ) 1
    (fun D => by
      change ‖derivativeMap μ D‖ ≤ 1 * ‖D‖
      simpa only [one_mul] using derivativeMap_norm_le μ D)

@[simp] theorem derivativeBundling_apply (D : Lp (P →L[ℝ] V) 2 μ) :
    derivativeBundling μ D = derivativeMap μ D := rfl

theorem derivativeBundling_norm_le_one : ‖derivativeBundling (P := P) (V := V) μ‖ ≤ 1 :=
  (derivativeBundling (P := P) (V := V) μ).opNorm_le_bound zero_le_one (fun D => by
    change ‖derivativeMap μ D‖ ≤ 1 * ‖D‖
    simpa only [one_mul] using derivativeMap_norm_le μ D)

end EulerLpDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-! Pointwise multilinear L² fields define genuine bounded multilinear maps into L². -/

noncomputable section


namespace EulerLpDerivative

open MeasureTheory Filter

variable {X P V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure X) (n : ℕ)

def multilinearBundling : Lp (P [×n]→L[ℝ] V) 2 μ →L[ℝ] (P [×n]→L[ℝ] Lp V 2 μ) := by
  let ev : P [×n]→L[ℝ] ((P [×n]→L[ℝ] V) →L[ℝ] V) :=
    (ContinuousLinearMap.id ℝ (P [×n]→L[ℝ] V)).flipMultilinear
  let lift : ((P [×n]→L[ℝ] V) →L[ℝ] V) →L[ℝ]
      (Lp (P [×n]→L[ℝ] V) 2 μ →L[ℝ] Lp V 2 μ) :=
    ContinuousLinearMap.compLpL₂ (𝕜 := ℝ) (E := P [×n]→L[ℝ] V) (F := V)
      (G := (P [×n]→L[ℝ] V) →L[ℝ] V) 2 μ
      (ContinuousLinearMap.id ℝ ((P [×n]→L[ℝ] V) →L[ℝ] V))
  exact (lift.compContinuousMultilinearMap ev).flipLinear

theorem multilinearBundling_ae (D : Lp (P [×n]→L[ℝ] V) 2 μ) (v : Fin n → P) :
    multilinearBundling (P := P) (V := V) μ n D v =ᵐ[μ] fun x => D x v := by
  let L : (P [×n]→L[ℝ] V) →L[ℝ] V :=
    (ContinuousLinearMap.id ℝ (P [×n]→L[ℝ] V)).flipMultilinear v
  exact ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
    (E := P [×n]→L[ℝ] V) (F := V) (σ := RingHom.id ℝ) L D

theorem multilinearBundling_apply_norm_le (D : Lp (P [×n]→L[ℝ] V) 2 μ) :
    ‖multilinearBundling (P := P) (V := V) μ n D‖ ≤ ‖D‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg D)
  intro v
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multilinearBundling_ae μ n D v] with x hx
  rw [hx, mul_comm]
  exact (D x).le_opNorm v

theorem multilinearBundling_norm_le_one :
    ‖multilinearBundling (P := P) (V := V) μ n‖ ≤ 1 := by
  apply (multilinearBundling (P := P) (V := V) μ n).opNorm_le_bound zero_le_one
  intro D
  simpa only [one_mul] using multilinearBundling_apply_norm_le μ n D

end EulerLpDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Reconstructing actual L² tensors from finitely many coordinate fields

This qualitative finite-dimensional construction supplies literal tensor-valued
L² derivatives. Quantitative Gevrey estimates continue to use the ordered-word
norms directly, and do not pass through these coordinate norm equivalences.
-/

noncomputable section

namespace EulerLpFiniteTensor

open MeasureTheory ContinuousLinearMap EulerSmoothLimit

variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

section Tuple

variable (μ : Measure X) {ι : Type*} [Fintype ι]

/-- A finite tuple of L² classes gives its literal product-valued L² class. -/
def tupleLp : (ι → Lp V 2 μ) →L[ℝ] Lp (ι → V) 2 μ := by
  classical
  exact ∑ i : ι, ((ContinuousLinearMap.single ℝ (fun _ : ι => V) i).compLpL 2 μ).comp
    (ContinuousLinearMap.proj i)

theorem tupleLp_ae (u : ι → Lp V 2 μ) :
    (tupleLp (V := V) (ι := ι) μ u : X → (ι → V)) =ᵐ[μ] fun x i => u i x := by
  classical
  let L (i : ι) : V →L[ℝ] (ι → V) := ContinuousLinearMap.single ℝ (fun _ : ι => V) i
  have hu : ∀ᵐ x ∂μ, ∀ i : ι, (L i).compLpL 2 μ (u i) x = L i (u i x) :=
    ae_all_iff.mpr (fun i => (L i).coeFn_compLpL (u i))
  have hs := Lp.coeFn_fun_finsetSum Finset.univ (fun i : ι => (L i).compLpL 2 μ (u i))
  have he : tupleLp (V := V) (ι := ι) μ u = ∑ i : ι, (L i).compLpL 2 μ (u i) := by
    simp only [tupleLp, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, L]
  filter_upwards [hu, hs] with x hx hsum
  rw [he, hsum]
  simp only [hx]
  ext j
  simp [L]

end Tuple

/-- Coordinate directions in the ordinary spatial domain. -/
def direction (i : Fin 3) : Space := EuclideanSpace.single i 1

def tensorCoordinates (n : ℕ) :
    (Space [×n]→L[ℝ] V) →L[ℝ] ((Fin n → Fin 3) → V) :=
  ContinuousLinearMap.pi (fun w =>
    (ContinuousLinearMap.id ℝ (Space [×n]→L[ℝ] V)).flipMultilinear (fun i => direction (w i)))

@[simp] theorem tensorCoordinates_apply (n : ℕ) (A : Space [×n]→L[ℝ] V)
    (w : Fin n → Fin 3) : tensorCoordinates n A w = A (fun i => direction (w i)) := rfl

theorem tensorCoordinates_injective (n : ℕ) :
    Function.Injective (tensorCoordinates (V := V) n) := by
  intro A B h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin n => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
  intro w
  have hw := congrFun h w
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change A (fun i => direction (w i)) = B (fun i => direction (w i))
  exact hw

variable [FiniteDimensional ℝ V]

/-- A fixed bounded left inverse of the finite coordinate evaluation map. -/
def tensorReassembly (n : ℕ) :
    ((Fin n → Fin 3) → V) →L[ℝ] (Space [×n]→L[ℝ] V) :=
  ((tensorCoordinates (V := V) n).toLinearMap.leftInverse).toContinuousLinearMap

@[simp] theorem tensorReassembly_coordinates (n : ℕ) (A : Space [×n]→L[ℝ] V) :
    tensorReassembly n (tensorCoordinates n A) = A :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (tensorCoordinates_injective n)) A

/-- Reconstruction is a genuine bounded map on the finite tuple of L² classes. -/
def tensorLpReassembly (μ : Measure X) (n : ℕ) :
    ((Fin n → Fin 3) → Lp V 2 μ) →L[ℝ] Lp (Space [×n]→L[ℝ] V) 2 μ :=
  ((tensorReassembly (V := V) n).compLpL 2 μ).comp (tupleLp (V := V) (ι := Fin n → Fin 3) μ)

theorem tensorLpReassembly_ae (μ : Measure X) (n : ℕ)
    (u : (Fin n → Fin 3) → Lp V 2 μ) :
    (tensorLpReassembly μ n u : X → (Space [×n]→L[ℝ] V)) =ᵐ[μ]
      fun x => tensorReassembly n (fun w => u w x) := by
  filter_upwards [(tensorReassembly (V := V) n).coeFn_compLpL (tupleLp (V := V) (ι := Fin n → Fin 3) μ u),
    tupleLp_ae μ u]
    with x h₁ h₂
  exact h₁.trans (congrArg (tensorReassembly n) h₂)

/-- If the coordinate L² classes represent a literal tensor field, their
reconstruction represents that field, with no integrability assumption on it. -/
theorem tensorLpReassembly_eq_ae (μ : Measure X) (n : ℕ)
    (u : (Fin n → Fin 3) → Lp V 2 μ) (f : X → (Space [×n]→L[ℝ] V))
    (h : ∀ w, (u w : X → V) =ᵐ[μ] fun x => f x (fun i => direction (w i))) :
    (tensorLpReassembly μ n u : X → (Space [×n]→L[ℝ] V)) =ᵐ[μ] f := by
  have ha : ∀ᵐ x ∂μ, ∀ w, u w x = f x (fun i => direction (w i)) := ae_all_iff.mpr h
  filter_upwards [tensorLpReassembly_ae μ n u, ha] with x hx hw
  rw [hx]
  have he : (fun w => u w x) = tensorCoordinates n (f x) := funext hw
  rw [he, tensorReassembly_coordinates]

end EulerLpFiniteTensor
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Spatial bounded maps on genuine Bochner time spaces

A bounded spatial map acts on each time slice. The lift commutes with actual
terminal integration and initial trace. These identities let spatial
translations and their difference quotients act on a fixed time Hilbert space.
-/

noncomputable section

namespace EulerTimeLpBoundedMap

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerTimeLp
  EulerTerminalTimePrimitive

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The actual pointwise lift of a bounded spatial map to Bochner L² time. -/
def timeLift (T : ℝ) (A : E →L[ℝ] F) : TimeLp T E →L[ℝ] TimeLp T F :=
  A.compLpL 2 (timeMeasure T)

theorem timeLift_ae (T : ℝ) (A : E →L[ℝ] F) (u : TimeLp T E) :
    timeLift T A u =ᵐ[timeMeasure T] fun t => A (u t) := A.coeFn_compLpL u

theorem timeLift_norm_le (T : ℝ) (A : E →L[ℝ] F) : ‖timeLift T A‖ ≤ ‖A‖ :=
  A.norm_compLpL_le

theorem timeLift_apply_norm_le (T : ℝ) (A : E →L[ℝ] F) (u : TimeLp T E) :
    ‖timeLift T A u‖ ≤ ‖A‖*‖u‖ := A.norm_compLp_le u

theorem timeLift_add (T : ℝ) (A B : E →L[ℝ] F) :
    timeLift T (A+B) = timeLift T A + timeLift T B := A.add_compLpL B

theorem timeLift_smul (T : ℝ) (c : ℝ) (A : E →L[ℝ] F) :
    timeLift T (c • A) = c • timeLift T A := A.smul_compLpL c

theorem timeLift_comp (T : ℝ) (A : F →L[ℝ] G) (B : E →L[ℝ] F) :
    timeLift T (A.comp B) = (timeLift T A).comp (timeLift T B) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [timeLift_ae T (A.comp B) u,
    timeLift_ae T A (timeLift T B u), timeLift_ae T B u] with t hab ha hb
  exact hab.trans ((congrArg A hb).symm.trans ha.symm)

theorem timeLift_id (T : ℝ) : timeLift T (ContinuousLinearMap.id ℝ E) =
    ContinuousLinearMap.id ℝ (TimeLp T E) := by
  apply ContinuousLinearMap.ext
  intro u
  exact Lp.ext (timeLift_ae T (ContinuousLinearMap.id ℝ E) u)

theorem zeroExtension_timeLift (T : ℝ) (A : E →L[ℝ] F) (u : TimeLp T E) :
    zeroExtension T (timeLift T A u) =ᵐ[volume] fun t => A (zeroExtension T u t) := by
  have h := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).1 (timeLift_ae T A u)
  filter_upwards [h] with t ht
  by_cases hmem : t ∈ Icc (0 : ℝ) T
  · simpa only [zeroExtension, indicator_of_mem hmem] using ht
  · simp only [zeroExtension, indicator_of_notMem hmem, map_zero]

/-- An isometric spatial map remains isometric on the actual time space. -/
theorem timeLift_norm_map (T : ℝ) (A : E →L[ℝ] F)
    (hA : ∀ x, ‖A x‖ = ‖x‖) (u : TimeLp T E) : ‖timeLift T A u‖ = ‖u‖ := by
  have he : ∀ᵐ t ∂timeMeasure T, ‖timeLift T A u t‖ = ‖u t‖ := by
    filter_upwards [timeLift_ae T A u] with t ht
    exact (congrArg norm ht).trans (hA (u t))
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h => h.le)))
    (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h => h.ge)))

/-- The actual pointwise lift of a linear spatial isometry. -/
def timeLiftIsometry (T : ℝ) (A : E →ₗᵢ[ℝ] F) : TimeLp T E →ₗᵢ[ℝ] TimeLp T F where
  toLinearMap := (timeLift T A.toContinuousLinearMap).toLinearMap
  norm_map' := timeLift_norm_map T A.toContinuousLinearMap A.norm_map

/-- Bounded spatial maps commute with the genuine Bochner terminal primitive. -/
theorem realPrimitive_timeLift [CompleteSpace E] [CompleteSpace F] (T : ℝ) (A : E →L[ℝ] F)
    (u : TimeLp T E) (t : ℝ) :
    realPrimitive T (timeLift T A u) t = A (realPrimitive T u t) := by
  change (∫ r in T..t, zeroExtension T (timeLift T A u) r) =
    A (∫ r in T..t, zeroExtension T u r)
  have h : (∫ r in T..t, zeroExtension T (timeLift T A u) r) =
      ∫ r in T..t, A (zeroExtension T u r) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [zeroExtension_timeLift T A u] with r hr
    exact fun _ => hr
  exact h.trans (A.intervalIntegral_comp_comm (zeroExtension_integrable T u).intervalIntegrable)

/-- The terminal-zero normalization is preserved by every bounded spatial map. -/
theorem initialTrace_timeLift [CompleteSpace E] [CompleteSpace F] (T : ℝ) (hT : 0 ≤ T)
    (A : E →L[ℝ] F) (u : TimeLp T E) :
    initialTrace T hT (timeLift T A u) = A (initialTrace T hT u) :=
  realPrimitive_timeLift T A u 0

/-- Commutation also holds as an equality of actual Bochner L² fields. -/
theorem primitiveTimeLp_timeLift [CompleteSpace E] [CompleteSpace F] (T : ℝ) (hT : 0 ≤ T)
    (A : E →L[ℝ] F) (u : TimeLp T E) :
    primitiveTimeLp T hT (timeLift T A u) = timeLift T A (primitiveTimeLp T hT u) := by
  apply Lp.ext
  filter_upwards [primitiveTimeLp_ae T hT (timeLift T A u),
    primitiveTimeLp_ae T hT u, timeLift_ae T A (primitiveTimeLp T hT u)] with t hAu hu ha
  exact hAu.trans ((realPrimitive_timeLift T A u t).trans ((congrArg A hu).symm.trans ha.symm))

section Adjoint

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The genuine time-space adjoint acts by the spatial adjoint at each time. -/
theorem timeLift_adjoint (T : ℝ) (A : H →L[ℝ] K) :
    (timeLift T A).adjoint = timeLift T A.adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeLift_ae T A v, timeLift_ae T A.adjoint u] with t ha hadj
  rw [ha, hadj, adjoint_inner_left]

end Adjoint

end EulerTimeLpBoundedMap
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Strong continuity of isometric spatial actions on time L²

This uses dominated convergence with the actual square-integrable time field.
It does not assume operator-norm continuity of spatial translations.
-/

noncomputable section

namespace EulerTimeLpBoundedMap

open MeasureTheory Set Filter EulerTimeLp
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pointwise formula for the square distance between two genuine lifted fields. -/
theorem timeLift_norm_sub_sq (T : ℝ) (A B : E →L[ℝ] E) (u : TimeLp T E) :
    ‖timeLift T A u-timeLift T B u‖^2 =
      ∫ t, ‖A (u t)-B (u t)‖^2 ∂timeMeasure T := by
  refine (norm_sq_eq_integral T (timeLift T A u-timeLift T B u)).trans ?_
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (timeLift T A u) (timeLift T B u),
    timeLift_ae T A u, timeLift_ae T B u] with t hs ha hb
  simp only [Pi.sub_apply, ha, hb] at hs
  exact congrArg (fun v : E => ‖v‖^2) hs

/-- A strongly continuous family of spatial isometries remains strongly
continuous on the genuine Bochner time space. -/
theorem timeLift_strongly_continuous {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (T : ℝ) (A : X → E →L[ℝ] E)
    (hA : ∀ x v, ‖A x v‖ = ‖v‖)
    (hc : ∀ v, Continuous (fun x => A x v)) (u : TimeLp T E) :
    Continuous (fun x => timeLift T (A x) u) := by
  apply continuous_iff_continuousAt.2
  intro x₀
  let g : X → ℝ → ℝ := fun x t => ‖A x (u t)-A x₀ (u t)‖^2
  have hm (x : X) : AEStronglyMeasurable (g x) (timeMeasure T) := by
    exact (((A x).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).sub
      ((A x₀).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))).norm.pow 2
  have hb (x : X) (t : ℝ) : ‖g x t‖ ≤ 4*‖u t‖^2 := by
    have hn : ‖A x (u t)-A x₀ (u t)‖ ≤ 2*‖u t‖ := by
      calc
        _ ≤ ‖A x (u t)‖+‖A x₀ (u t)‖ := norm_sub_le _ _
        _ = 2*‖u t‖ := by rw [hA, hA]; ring
    calc
      ‖g x t‖ = ‖A x (u t)-A x₀ (u t)‖^2 := Real.norm_of_nonneg (sq_nonneg _)
      _ ≤ (2*‖u t‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = 4*‖u t‖^2 := by ring
  have hi : Integrable (fun t => 4*‖u t‖^2) (timeMeasure T) :=
    ((Lp.memLp u).integrable_norm_pow (by norm_num)).const_mul 4
  have hl (t : ℝ) : Tendsto (fun x => g x t) (𝓝 x₀) (𝓝 (0 : ℝ)) := by
    have h := (((hc (u t)).tendsto x₀).sub_const (A x₀ (u t))).norm.pow 2
    simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using h
  have hint : Tendsto (fun x => ∫ t, g x t ∂timeMeasure T) (𝓝 x₀) (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (fun t => 4*‖u t‖^2)
        (Eventually.of_forall hm) (Eventually.of_forall (fun x => Eventually.of_forall (hb x))) hi
        (Eventually.of_forall hl))
  have hs : Tendsto (fun x => ‖timeLift T (A x) u-timeLift T (A x₀) u‖^2)
      (𝓝 x₀) (𝓝 (0 : ℝ)) := by
    exact hint.congr' (Eventually.of_forall (fun x => (timeLift_norm_sub_sq T (A x) (A x₀) u).symm))
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hroot

end EulerTimeLpBoundedMap
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual spatial translations of the fixed mean time space

Translation preserves ordinary solenoidal L² and its Bochner time space. The
action is isometric and strongly continuous and commutes with the actual
terminal primitive and initial trace.
-/

noncomputable section

namespace EulerMeanTimeTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerTimeLp EulerTerminalTimePrimitive EulerTimeLpBoundedMap

/-- Spatial translation restricted to the actual ordinary solenoidal space. -/
def solenoidalTranslation (a : Space) : solenoidalSpace →ₗᵢ[ℝ] solenoidalSpace where
  toLinearMap := ((translation a).toLinearMap.comp solenoidalSpace.subtype).codRestrict
    solenoidalSpace (fun u => translation_solenoidal_mem a u.property)
  norm_map' := fun u => (translation a).norm_map (u : L2)

@[simp] theorem solenoidalTranslation_coe (a : Space) (u : solenoidalSpace) :
    (solenoidalTranslation a u : L2) = translation a (u : L2) := rfl

theorem solenoidalTranslation_add (a b : Space) (u : solenoidalSpace) :
    solenoidalTranslation a (solenoidalTranslation b u) = solenoidalTranslation (a+b) u :=
  Subtype.ext (translation_add a b (u : L2))

@[simp] theorem solenoidalTranslation_zero (u : solenoidalSpace) :
    solenoidalTranslation 0 u = u := Subtype.ext (translation_zero (u : L2))

/-- Strong continuity is proved for every ordinary L² equivalence class. -/
theorem translation_continuous (u : L2) : Continuous (fun a : Space => translation a u) := by
  let g : Space → C(Space, Space) := fun a => ⟨fun x => x+a, continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hg
    (fun a => measurePreserving_add_right (volume : Measure Space) a) (by norm_num)

/-- The same strong continuity holds on the closed solenoidal subspace. -/
theorem solenoidalTranslation_continuous (u : solenoidalSpace) :
    Continuous (fun a : Space => solenoidalTranslation a u) :=
  (translation_continuous (u : L2)).subtype_mk (fun a => translation_solenoidal_mem a u.property)

/-- Actual spatial translation at every Bochner time slice. -/
def timeTranslation (T : ℝ) (a : Space) : TimeLp T L2 →ₗᵢ[ℝ] TimeLp T L2 :=
  timeLiftIsometry T (translation a)

/-- Actual spatial translation on the fixed solenoidal time Hilbert space. -/
def timeSolenoidalTranslation (T : ℝ) (a : Space) :
    TimeLp T solenoidalSpace →ₗᵢ[ℝ] TimeLp T solenoidalSpace :=
  timeLiftIsometry T (solenoidalTranslation a)

theorem timeTranslation_ae (T : ℝ) (a : Space) (u : TimeLp T L2) :
    timeTranslation T a u =ᵐ[timeMeasure T] fun t => translation a (u t) :=
  timeLift_ae T (translation a).toContinuousLinearMap u

theorem timeSolenoidalTranslation_ae (T : ℝ) (a : Space) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalTranslation T a u =ᵐ[timeMeasure T] fun t => solenoidalTranslation a (u t) :=
  timeLift_ae T (solenoidalTranslation a).toContinuousLinearMap u

theorem timeTranslation_add (T : ℝ) (a b : Space) (u : TimeLp T L2) :
    timeTranslation T a (timeTranslation T b u) = timeTranslation T (a+b) u := by
  apply Lp.ext
  filter_upwards [timeTranslation_ae T a (timeTranslation T b u), timeTranslation_ae T b u,
    timeTranslation_ae T (a+b) u] with t ha hb hab
  exact (ha.trans (congrArg (translation a) hb)).trans ((translation_add a b (u t)).trans hab.symm)

@[simp] theorem timeTranslation_zero (T : ℝ) (u : TimeLp T L2) : timeTranslation T 0 u = u := by
  apply Lp.ext
  filter_upwards [timeTranslation_ae T 0 u] with t ht
  exact ht.trans (translation_zero (u t))

theorem timeSolenoidalTranslation_add (T : ℝ) (a b : Space) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalTranslation T a (timeSolenoidalTranslation T b u) =
      timeSolenoidalTranslation T (a+b) u := by
  apply Lp.ext
  filter_upwards [timeSolenoidalTranslation_ae T a (timeSolenoidalTranslation T b u),
    timeSolenoidalTranslation_ae T b u, timeSolenoidalTranslation_ae T (a+b) u] with t ha hb hab
  exact (ha.trans (congrArg (solenoidalTranslation a) hb)).trans
    ((solenoidalTranslation_add a b (u t)).trans hab.symm)

@[simp] theorem timeSolenoidalTranslation_zero (T : ℝ) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalTranslation T 0 u = u := by
  apply Lp.ext
  filter_upwards [timeSolenoidalTranslation_ae T 0 u] with t ht
  exact ht.trans (solenoidalTranslation_zero (u t))

/-- The actual spatial action is continuous in translation for every time-L² field. -/
theorem timeTranslation_continuous (T : ℝ) (u : TimeLp T L2) :
    Continuous (fun a : Space => timeTranslation T a u) :=
  timeLift_strongly_continuous T (fun a => (translation a).toContinuousLinearMap)
    (fun a => (translation a).norm_map) translation_continuous u

/-- Strong continuity on the fixed mean derivative space. -/
theorem timeSolenoidalTranslation_continuous (T : ℝ) (u : TimeLp T solenoidalSpace) :
    Continuous (fun a : Space => timeSolenoidalTranslation T a u) :=
  timeLift_strongly_continuous T (fun a => (solenoidalTranslation a).toContinuousLinearMap)
    (fun a => (solenoidalTranslation a).norm_map) solenoidalTranslation_continuous u

theorem timeTranslation_realPrimitive (T : ℝ) (a : Space) (u : TimeLp T L2) (t : ℝ) :
    realPrimitive T (timeTranslation T a u) t = translation a (realPrimitive T u t) :=
  realPrimitive_timeLift T (translation a).toContinuousLinearMap u t

theorem timeSolenoidalTranslation_realPrimitive (T : ℝ) (a : Space)
    (u : TimeLp T solenoidalSpace) (t : ℝ) :
    realPrimitive T (timeSolenoidalTranslation T a u) t =
      solenoidalTranslation a (realPrimitive T u t) :=
  realPrimitive_timeLift T (solenoidalTranslation a).toContinuousLinearMap u t

theorem timeTranslation_initialTrace (T : ℝ) (hT : 0 ≤ T) (a : Space) (u : TimeLp T L2) :
    initialTrace T hT (timeTranslation T a u) = translation a (initialTrace T hT u) :=
  initialTrace_timeLift T hT (translation a).toContinuousLinearMap u

theorem timeSolenoidalTranslation_initialTrace (T : ℝ) (hT : 0 ≤ T) (a : Space)
    (u : TimeLp T solenoidalSpace) :
    initialTrace T hT (timeSolenoidalTranslation T a u) =
      solenoidalTranslation a (initialTrace T hT u) :=
  initialTrace_timeLift T hT (solenoidalTranslation a).toContinuousLinearMap u

theorem timeTranslation_primitiveTimeLp (T : ℝ) (hT : 0 ≤ T) (a : Space) (u : TimeLp T L2) :
    primitiveTimeLp T hT (timeTranslation T a u) = timeTranslation T a (primitiveTimeLp T hT u) :=
  primitiveTimeLp_timeLift T hT (translation a).toContinuousLinearMap u

theorem timeSolenoidalTranslation_primitiveTimeLp (T : ℝ) (hT : 0 ≤ T) (a : Space)
    (u : TimeLp T solenoidalSpace) :
    primitiveTimeLp T hT (timeSolenoidalTranslation T a u) =
      timeSolenoidalTranslation T a (primitiveTimeLp T hT u) :=
  primitiveTimeLp_timeLift T hT (solenoidalTranslation a).toContinuousLinearMap u

end EulerMeanTimeTranslation
end
end EulerChunkUnit


