-- Prove2me | Definitions.hex_00.hex_be.Def_EulerChunk3641_013bz2
-- name    : EulerChunk3641_013bz2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:14:42.689509+00:00
-- url     : https://prove2.me/theorems/00be183c-1720-531d-8e5d-24182ec9338a
-- title:
--   EulerChunk3641_013bz2
-- statement:
--   EulerChunk3641_013bz2 is the next chunk in the Euler comparator development, following the published chunk 013a2. It continues the analytic construction with the same statements and proofs as the staged chunk 013bz apart from the updated predecessor import to 013a2.
-- source:
--   Local v4.33.1 port; see handoffs/euler/013bz2/chunk_013bz2.lean (gate run175).

import Definitions.hex_ba.hex_f4.Def_EulerChunk3641_013a2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

section EulerChunkUnit

/-!
# Actual smooth L² multiplication by bounded smooth coefficients

The coefficient derivatives are genuine uniform-norm jets. The product
derivatives are actual Fréchet derivatives, proved square integrable by the
Leibniz estimate. The derivative identity remains a literal function equality.
-/

noncomputable section

namespace EulerLpSmoothCoefficientProduct

open MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLpTranslation EulerLpTranslation.SmoothL2Field Filter
open scoped ContDiff BoundedContinuousFunction

universe u v
variable {K : Type v} [TopologicalSpace K] [CompactSpace K]
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem product_memLp (A : SmoothCoefficientPath K (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) (n : ℕ) :
    MemLp (iteratedFDeriv ℝ n (fun x => A.field t x (f.field x))) 2 volume := by
  let g : ℕ → Space → ℝ := fun i x =>
    ((n.choose i : ℝ)*‖A.jet i t‖)*‖iteratedFDeriv ℝ (n-i) f.field x‖
  have hg (i : ℕ) : MemLp (g i) 2 volume :=
    (f.integrable (n-i)).norm.const_mul _
  have hsum : MemLp (∑ i ∈ Finset.range (n+1), g i) 2 volume :=
    memLp_finsetSum' _ (fun i _ => hg i)
  have hm : AEStronglyMeasurable
      (iteratedFDeriv ℝ n (fun x => A.field t x (f.field x))) volume :=
    (((A.smooth t).clm_apply f.smooth).continuous_iteratedFDeriv (m := n) ENat.LEInfty.out).aestronglyMeasurable
  apply hsum.mono' hm
  apply Eventually.of_forall
  intro x
  apply (norm_iteratedFDeriv_clm_apply (A.smooth t) f.smooth x (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))).trans
  simp only [Finset.sum_apply, g]
  apply Finset.sum_le_sum
  intro i _
  have hA : ‖iteratedFDeriv ℝ i (A.field t : Space → V →L[ℝ] W) x‖ ≤ ‖A.jet i t‖ := by
    rw [← A.jet_eq]
    exact (A.jet i t).norm_coe_le_norm x
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)) (norm_nonneg _)

def product (A : SmoothCoefficientPath K (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) : SmoothL2Field W where
  field x := A.field t x (f.field x)
  smooth := (A.smooth t).clm_apply f.smooth
  integrable := product_memLp A t f

@[simp] theorem product_field (A : SmoothCoefficientPath K (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) (x : Space) : (product A t f).field x = A.field t x (f.field x) := rfl

theorem product_toLp (A : SmoothCoefficientPath K (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) :
    (product A t f).toLp = EulerLpOperatorField.full volume (A.field t) f.toLp := by
  apply Lp.ext
  filter_upwards [(product A t f).toLp_ae,
    EulerLpOperatorField.full_ae volume (A.field t) f.toLp, f.toLp_ae] with x h₁ h₂ h₃
  exact h₁.trans ((congrArg (A.field t x) h₃).symm.trans h₂.symm)

def leftDerivative (A : SmoothCoefficientPath K (V →L[ℝ] W)) :
    SmoothCoefficientPath K (V →L[ℝ] (Space →L[ℝ] W)) :=
  SmoothCoefficientPath.map (flipₗᵢ ℝ Space V W).toContinuousLinearEquiv.toContinuousLinearMap A.derivative

def rightDerivative (A : SmoothCoefficientPath K (V →L[ℝ] W)) :
    SmoothCoefficientPath K ((Space →L[ℝ] V) →L[ℝ] (Space →L[ℝ] W)) :=
  SmoothCoefficientPath.map (compL ℝ Space V W) A

theorem product_derivative_field (A : SmoothCoefficientPath K (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) :
    (product A t f).derivative.field =
      (addField (product (rightDerivative A) t f.derivative)
        (product (leftDerivative A) t f)).field := by
  funext x
  have hd := ((A.smooth t).differentiable (by simp) x).hasFDerivAt.clm_apply
    (f.smooth.differentiable (by simp) x).hasFDerivAt
  apply ContinuousLinearMap.ext
  intro w
  have he := congrArg (fun D : Space →L[ℝ] W => D w) hd.fderiv
  have hflip (D : Space →L[ℝ] V →L[ℝ] W) (v : V) (a : Space) :
      (flipₗᵢ ℝ Space V W).toContinuousLinearEquiv.toContinuousLinearMap D v a = D a v := rfl
  simpa only [product, addField_field, SmoothL2Field.derivative,
    leftDerivative, rightDerivative, SmoothCoefficientPath.map_apply,
    SmoothCoefficientPath.derivative, SmoothCoefficientPath.derivativeField_eq,
    hflip, flip_apply, compL_apply, comp_apply, add_apply] using he

theorem jetLp_congr (f g : SmoothL2Field V) (h : f.field = g.field) (n : ℕ) :
    f.jetLp n = g.jetLp n := by
  apply Lp.ext
  filter_upwards [f.jetLp_ae n, g.jetLp_ae n] with x h₁ h₂
  rw [h₁, h₂, h]

theorem product_derivative_jetLp (A : SmoothCoefficientPath K (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) (n : ℕ) :
    (product A t f).derivative.jetLp n =
      (product (rightDerivative A) t f.derivative).jetLp n+
        (product (leftDerivative A) t f).jetLp n :=
  (jetLp_congr _ _ (product_derivative_field A t f) n).trans (jetLp_addField _ _ n)

end EulerLpSmoothCoefficientProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Continuity of actual L² product jets

The ordinary derivative product rule reduces each spatial order to lower
orders with differentiated bounded coefficients. This proves continuity of
the genuine L² jets, including for operator-valued derivatives.
-/

noncomputable section

namespace EulerLpSmoothCoefficientProduct

open MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLpTranslation EulerLpTranslation.SmoothL2Field Filter
open scoped ContDiff BoundedContinuousFunction

universe u v
variable {K : Type v} [TopologicalSpace K] [CompactSpace K]
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem jetLp_zero_from_value (f : SmoothL2Field V) :
    f.jetLp 0 =
      (continuousMultilinearCurryFin0 ℝ Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume f.toLp := by
  let L : V →L[ℝ] (Space [×0]→L[ℝ] V) :=
    (continuousMultilinearCurryFin0 ℝ Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [f.jetLp_ae 0, L.coeFn_compLpL f.toLp, f.toLp_ae] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, iteratedFDeriv_zero_eq_comp]
  rfl

theorem jetLp_succ_from_derivative (f : SmoothL2Field V) (n : ℕ) :
    f.jetLp (n+1) =
      (continuousMultilinearCurryRightEquiv' ℝ n Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume (f.derivative.jetLp n) := by
  let L : (Space [×n]→L[ℝ] (Space →L[ℝ] V)) →L[ℝ] (Space [×(n+1)]→L[ℝ] V) :=
    (continuousMultilinearCurryRightEquiv' ℝ n Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [f.jetLp_ae (n+1),
    ContinuousLinearMap.coeFn_compLpL (𝕜 := ℝ) (𝕜' := ℝ)
      (E := Space [×n]→L[ℝ] (Space →L[ℝ] V)) (F := Space [×(n+1)]→L[ℝ] V)
      (σ := RingHom.id ℝ) L (f.derivative.jetLp n), f.derivative.jetLp_ae n] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, iteratedFDeriv_succ_eq_comp_right]
  rfl

theorem continuous_product_value (A : SmoothCoefficientPath K (V →L[ℝ] W))
    (f : K → SmoothL2Field V) (hf : Continuous (fun t => (f t).jetLp 0)) :
    Continuous (fun t => (product A t (f t)).toLp) := by
  have hm : Continuous (fun t => EulerLpOperatorField.full volume (A.field t)) :=
    (EulerLpOperatorField.fullMap (E := V) (F := W) volume).continuous.comp A.field.continuous
  have he : (fun t => (product A t (f t)).toLp) =
      fun t => EulerLpOperatorField.full volume (A.field t) (f t).toLp :=
    funext (fun t => product_toLp A t (f t))
  rw [he]
  exact hm.clm_apply (continuous_toLp f hf)

private theorem continuous_product_jet_aux (n : ℕ) :
    ∀ (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (A : SmoothCoefficientPath K (V →L[ℝ] W)) (f : K → SmoothL2Field V),
      (∀ k, Continuous (fun t => (f t).jetLp k)) →
      Continuous (fun t => (product A t (f t)).jetLp n) := by
  induction n with
  | zero =>
    intro V W _ _ _ _ A f hf
    have he : (fun t => (product A t (f t)).jetLp 0) =
        fun t => (continuousMultilinearCurryFin0 ℝ Space W).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
          2 volume (product A t (f t)).toLp :=
      funext (fun t => jetLp_zero_from_value (product A t (f t)))
    rw [he]
    exact ContinuousLinearMap.continuous _ |>.comp (continuous_product_value A f (hf 0))
  | succ n ih =>
    intro V W _ _ _ _ A f hf
    have hright := ih (Space →L[ℝ] V) (Space →L[ℝ] W) (rightDerivative A)
      (fun t => (f t).derivative) (continuous_jetLp_derivative f hf)
    have hleft := ih V (Space →L[ℝ] W) (leftDerivative A) f hf
    have hd : Continuous (fun t => (product A t (f t)).derivative.jetLp n) := by
      have he : (fun t => (product A t (f t)).derivative.jetLp n) =
          (fun t => (product (rightDerivative A) t (f t).derivative).jetLp n)+
            (fun t => (product (leftDerivative A) t (f t)).jetLp n) :=
        funext (fun t => product_derivative_jetLp A t (f t) n)
      rw [he]
      exact hright.add hleft
    have he : (fun t => (product A t (f t)).jetLp (n+1)) =
        fun t => (continuousMultilinearCurryRightEquiv' ℝ n Space W).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
          2 volume ((product A t (f t)).derivative.jetLp n) :=
      funext (fun t => jetLp_succ_from_derivative (product A t (f t)) n)
    rw [he]
    exact ContinuousLinearMap.continuous _ |>.comp hd

/-- Every actual product jet is continuous in L², with no product-regularity hypothesis. -/
theorem continuous_product_jet (A : SmoothCoefficientPath K (V →L[ℝ] W))
    (f : K → SmoothL2Field V) (hf : ∀ n, Continuous (fun t => (f t).jetLp n)) (n : ℕ) :
    Continuous (fun t => (product A t (f t)).jetLp n) :=
  continuous_product_jet_aux n V W A f hf

end EulerLpSmoothCoefficientProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual multiplication closure for admissible mean forcing. -/

noncomputable section

namespace EulerMeanPacketProvider.Forcing

open Set EulerSmoothLimit EulerMeanCoefficients EulerPacketProfileRecursion
  EulerLpSmoothCoefficientProduct

variable {D : Data} {raw : VectorField}

/-- Multiplying the raw field by a genuinely bounded smooth coefficient path
preserves all actual L² spatial jets and their time continuity. -/
def multiply (G : Forcing D raw) (A : SmoothCoefficientPath (Icc (0 : ℝ) D.T) (Space →L[ℝ] Space)) :
    Forcing D (fun z => A.field (D.clamp z.1) z.2.1 (raw z)) :=
  ofSlices (fun r => product A (D.clamp r) (G.slices r))
    (fun n => by
      simpa only [Data.clamp_coe] using continuous_product_jet A
        (fun t : Icc (0 : ℝ) D.T => G.slices t) G.jets_continuous n)
    (fun t x θ => by rw [G.raw_eq t x θ]; rfl)

end EulerMeanPacketProvider.Forcing
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual bounded continuous representatives from smooth L² jets

The bounded map into uniform-norm fields is built from the already proved
Sobolev point evaluation. A finite coordinate reconstruction extends it to
any finite-dimensional real target. It is used only for qualitative closure;
the sharp word estimates use their previously proved direct bounds.
-/

noncomputable section

namespace EulerMeanSobolevBoundedField

open MeasureTheory Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanSmoothRepresentative EulerCylinderSobolevSpace EulerSobolevPointEvaluation
  EulerLpTranslation.SmoothL2Field EulerLpDerivative
open scoped BoundedContinuousFunction ContDiff

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The genuine cylinder Sobolev representative, restricted to ordinary space. -/
def sobolevField (u : SobolevSpace 1 3) : Space →ᵇ Space :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => pointEvaluation 1 (x,0) u)
    ((EulerSobolevPointEvaluation.representative_continuous 1 u).comp
      (continuous_id.prodMk continuous_const))
    (sobolevEmbeddingConstant 1 3*‖u‖) (fun x => EulerSobolevPointEvaluation.representative_bound 1 u (x,0))

theorem sobolevField_norm (u : SobolevSpace 1 3) :
    ‖sobolevField u‖ ≤ sobolevEmbeddingConstant 1 3*‖u‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (sobolevEmbeddingConstant_nonneg 1 3) (norm_nonneg u)) _

def sobolevLinear : SobolevSpace 1 3 →ₗ[ℝ] (Space →ᵇ Space) where
  toFun := sobolevField
  map_add' u v := by
    apply BoundedContinuousFunction.ext
    intro x
    exact (pointEvaluation 1 (x,0)).map_add u v
  map_smul' c u := by
    apply BoundedContinuousFunction.ext
    intro x
    exact (pointEvaluation 1 (x,0)).map_smul c u

/-- Sobolev evaluation is bounded in the uniform norm, not just pointwise. -/
def sobolevMap : SobolevSpace 1 3 →L[ℝ] (Space →ᵇ Space) :=
  sobolevLinear.mkContinuous (sobolevEmbeddingConstant 1 3) sobolevField_norm

def spaceField (A : EulerLpTranslation.SmoothL2Field Space) : Space →ᵇ Space :=
  sobolevMap (ordinarySobolev 3 A.toLp A.translation_contDiff)

@[simp] theorem spaceField_apply (A : EulerLpTranslation.SmoothL2Field Space) (x : Space) :
    spaceField A x = A.field x := by
  have he := representative_unique A.toLp A.translation_contDiff A.field A.smooth.continuous A.toLp_ae
  exact (pointEvaluation_ordinary A.toLp A.translation_contDiff x).trans (congrFun he x)

theorem continuous_spaceField {K : Type*} [TopologicalSpace K]
    (A : K → EulerLpTranslation.SmoothL2Field Space)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) : Continuous (fun t => spaceField (A t)) := by
  apply sobolevMap.continuous.comp
  apply ordinarySobolev_continuous 3 (fun t => (A t).toLp) (fun t => (A t).translation_contDiff)
  intro n _
  have he : (fun t => iteratedFDeriv ℝ n (fun a : Space => translation a (A t).toLp) 0) =
      fun t => multilinearBundling (P := Space) (V := Space) volume n ((A t).jetLp n) := by
    funext t
    have h := (A t).iteratedFDeriv_translation_eq n 0
    rw [EulerLpTranslation.translation_zero] at h
    simpa only [EulerLpTranslation.translation, EulerMeanSolenoidal.translation] using h
  rw [he]
  exact (multilinearBundling (P := Space) (V := Space) volume n).continuous.comp (hA n)

def scalarEmbedding : ℝ →L[ℝ] Space :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) 1)

def scalarField (A : EulerLpTranslation.SmoothL2Field ℝ) : Space →ᵇ ℝ :=
  (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).compLeftContinuousBounded Space
    (spaceField (mapField scalarEmbedding A))

@[simp] theorem scalarField_apply (A : EulerLpTranslation.SmoothL2Field ℝ) (x : Space) :
    scalarField A x = A.field x := by
  change (spaceField (mapField scalarEmbedding A) x) (0 : Fin 3) = _
  rw [spaceField_apply]
  simp [scalarEmbedding]

theorem continuous_scalarField {K : Type*} [TopologicalSpace K]
    (A : K → EulerLpTranslation.SmoothL2Field ℝ)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) : Continuous (fun t => scalarField (A t)) :=
  ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).compLeftContinuousBounded Space).continuous.comp
    (continuous_spaceField (fun t => mapField scalarEmbedding (A t))
      (continuous_jetLp_mapField scalarEmbedding A hA))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def coordinate (i : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ :=
  ((Module.finBasis ℝ V).coord i).toContinuousLinearMap

def coordinateVector (i : Fin (Module.finrank ℝ V)) : ℝ →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Module.finBasis ℝ V i)

/-- Reconstruct a bounded field from the finitely many actual scalar coordinates. -/
def finiteField (A : EulerLpTranslation.SmoothL2Field V) : Space →ᵇ V :=
  ∑ i : Fin (Module.finrank ℝ V), (coordinateVector i).compLeftContinuousBounded Space
    (scalarField (mapField (coordinate i) A))

@[simp] theorem finiteField_apply (A : EulerLpTranslation.SmoothL2Field V) (x : Space) :
    finiteField A x = A.field x := by
  simp only [finiteField, BoundedContinuousFunction.sum_apply]
  change (∑ i : Fin (Module.finrank ℝ V), coordinateVector i (scalarField (mapField (coordinate i) A) x)) = _
  simp only [scalarField_apply, mapField_field]
  exact (Module.finBasis ℝ V).sum_repr (A.field x)

/-- Continuity of the real L² spatial jets implies continuity in the uniform field norm. -/
theorem continuous_finiteField {K : Type*} [TopologicalSpace K]
    (A : K → EulerLpTranslation.SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) : Continuous (fun t => finiteField (A t)) := by
  apply continuous_finsetSum
  intro i _
  exact ((coordinateVector (V := V) i).compLeftContinuousBounded Space).continuous.comp
    (continuous_scalarField (fun t => mapField (coordinate i) (A t))
      (continuous_jetLp_mapField (coordinate i) A hA))

end EulerMeanSobolevBoundedField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Every actual spatial derivative tensor remains a smooth L² field. -/

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory ContinuousLinearMap EulerSmoothLimit
open scoped ContDiff

universe u v

private def jetFieldAux (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
      SmoothL2Field V → SmoothL2Field (Space [×n]→L[ℝ] V) :=
  Nat.rec (motive := fun n => ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
      SmoothL2Field V → SmoothL2Field (Space [×n]→L[ℝ] V))
    (fun V _ _ A => mapField (V := V) (W := Space [×0]→L[ℝ] V)
      (continuousMultilinearCurryFin0 ℝ Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap A)
    (fun n ih V _ _ A => mapField
      (V := Space [×n]→L[ℝ] (Space →L[ℝ] V)) (W := Space [×(n+1)]→L[ℝ] V)
      (continuousMultilinearCurryRightEquiv' ℝ n Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (ih (Space →L[ℝ] V) A.derivative)) n

def jetField (n : ℕ) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothL2Field V) : SmoothL2Field (Space [×n]→L[ℝ] V) := jetFieldAux n V A

@[simp] theorem jetField_zero {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothL2Field V) :
    jetField 0 A = mapField (V := V) (W := Space [×0]→L[ℝ] V)
      (continuousMultilinearCurryFin0 ℝ Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap A := rfl

@[simp] theorem jetField_succ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothL2Field V) (n : ℕ) :
    jetField (n+1) A = mapField
      (V := Space [×n]→L[ℝ] (Space →L[ℝ] V)) (W := Space [×(n+1)]→L[ℝ] V)
      (continuousMultilinearCurryRightEquiv' ℝ n Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (jetField n A.derivative) := rfl

private theorem jetField_field_aux (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothL2Field V) (x : Space),
      (jetField n A).field x = iteratedFDeriv ℝ n A.field x := by
  induction n with
  | zero =>
    intro V _ _ A x
    change (continuousMultilinearCurryFin0 ℝ Space V).symm (A.field x) = _
    rw [iteratedFDeriv_zero_eq_comp]
    rfl
  | succ n ih =>
    intro V _ _ A x
    change (continuousMultilinearCurryRightEquiv' ℝ n Space V).symm
      ((jetField n A.derivative).field x) = _
    rw [ih (Space →L[ℝ] V) A.derivative x, iteratedFDeriv_succ_eq_comp_right]
    rfl

@[simp] theorem jetField_field {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothL2Field V) (n : ℕ) (x : Space) :
    (jetField n A).field x = iteratedFDeriv ℝ n A.field x :=
  jetField_field_aux n V A x

theorem jetField_toLp {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothL2Field V) (n : ℕ) : (jetField n A).toLp = A.jetLp n := by
  apply Lp.ext
  filter_upwards [(jetField n A).toLp_ae, A.jetLp_ae n] with x h₁ h₂
  exact h₁.trans ((jetField_field A n x).trans h₂.symm)

variable {K : Type v} [TopologicalSpace K]

private theorem continuous_jetField_jet_aux (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : K → SmoothL2Field V),
      (∀ k, Continuous (fun t => (A t).jetLp k)) →
      ∀ k, Continuous (fun t => (jetField n (A t)).jetLp k) := by
  induction n with
  | zero =>
    intro V _ _ A hA k
    have he : (fun t => (jetField 0 (A t)).jetLp k) =
        (fun t => (mapField (V := V) (W := Space [×0]→L[ℝ] V)
          (continuousMultilinearCurryFin0 ℝ Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap
          (A t)).jetLp k) :=
      funext fun t => congrArg (fun F => F.jetLp k) (jetField_zero (A t))
    rw [he]
    exact continuous_jetLp_mapField (V := V) (W := Space [×0]→L[ℝ] V)
      (continuousMultilinearCurryFin0 ℝ Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap A hA k
  | succ n ih =>
    intro V _ _ A hA k
    have hd : ∀ j, Continuous (fun t => (A t).derivative.jetLp j) :=
      continuous_jetLp_derivative A hA
    have hr : ∀ j, Continuous (fun t => (jetField n (A t).derivative).jetLp j) :=
      ih (Space →L[ℝ] V) (fun t => (A t).derivative) hd
    have he : (fun t => (jetField (n+1) (A t)).jetLp k) =
        (fun t => (mapField
          (V := Space [×n]→L[ℝ] (Space →L[ℝ] V)) (W := Space [×(n+1)]→L[ℝ] V)
          (continuousMultilinearCurryRightEquiv' ℝ n Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap
          (jetField n (A t).derivative)).jetLp k) :=
      funext fun t => congrArg (fun F => F.jetLp k) (jetField_succ (A t) n)
    rw [he]
    apply continuous_jetLp_mapField
      (V := Space [×n]→L[ℝ] (Space →L[ℝ] V)) (W := Space [×(n+1)]→L[ℝ] V)
      (continuousMultilinearCurryRightEquiv' ℝ n Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (fun t => jetField n (A t).derivative) hr

theorem continuous_jetField_jet {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : K → SmoothL2Field V) (hA : ∀ k, Continuous (fun t => (A t).jetLp k)) (n k : ℕ) :
    Continuous (fun t => (jetField n (A t)).jetLp k) :=
  continuous_jetField_jet_aux n V A hA k

end EulerLpTranslation.SmoothL2Field
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual bounded smooth coefficient paths from smooth L² jets

Finite-dimensional Sobolev evaluation supplies the uniform norm at every
spatial order. The resulting coefficient path contains the original field
and its actual derivative tensors; no bounded-derivative hypothesis is added.
-/

noncomputable section

namespace EulerMeanSobolevBoundedField

open MeasureTheory EulerSmoothLimit EulerMeanCoefficients EulerLpTranslation
  EulerLpTranslation.SmoothL2Field
open scoped BoundedContinuousFunction ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local instance tensorFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Space [×n]→L[ℝ] V) := by
  let J : (Space [×n]→L[ℝ] V) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => Space) V :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  exact FiniteDimensional.of_injective J ContinuousMultilinearMap.toMultilinearMap_injective

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The actual raw L² family as a uniformly smooth bounded coefficient path. -/
def coefficientPath (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) : SmoothCoefficientPath K V where
  field := ⟨fun t => finiteField (A t), continuous_finiteField A hA⟩
  smooth t := by
    change ContDiff ℝ ∞ (fun x => finiteField (A t) x)
    simpa only [finiteField_apply] using (A t).smooth
  jet n := ⟨fun t => finiteField (jetField n (A t)),
    continuous_finiteField (fun t => jetField n (A t)) (continuous_jetField_jet A hA n)⟩
  jet_eq n t x := by
    change finiteField (jetField n (A t)) x =
      iteratedFDeriv ℝ n (fun y => finiteField (A t) y) x
    simp only [finiteField_apply, jetField_field]

@[simp] theorem coefficientPath_apply (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) (t : K) (x : Space) :
    (coefficientPath A hA).field t x = (A t).field x := finiteField_apply _ _

end EulerMeanSobolevBoundedField
end
end EulerChunkUnit


