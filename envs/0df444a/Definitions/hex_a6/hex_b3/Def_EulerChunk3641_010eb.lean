-- Prove2me | Definitions.hex_a6.hex_b3.Def_EulerChunk3641_010eb
-- name    : EulerChunk3641_010eb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:17:54.722337+00:00
-- url     : https://prove2.me/theorems/a6b37d9f-31f3-5469-b16b-1eb298114d03
-- title:
--   Euler chunk 010eb
-- statement:
--   Chunk 010eb seq7 after 010ea per POST-SEQUENCE.md. Predecessor Euler010ea job d4328ac0 PUBLISHED theorem fd3f2975-7ff5-5c32-b51f-34529454ea82 this run (PENDING run108); metadata STAGED-VERIFIED-NARROWED-REPOINTED-010bb_f2 sandbox OK 18s; L1 import Definitions.Def_EulerChunk3641_010ea (gate verified); 0 bans; stripped name EulerChunk3641_010eb.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/010eb/chunk_010eb.lean (gate run109).

import Definitions.hex_fd.hex_3f.Def_EulerChunk3641_010ea
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate

section EulerChunkUnit

/-! The correction coefficients constructed from the prescribed deformation.
The order-zero terms have the positive sign of the transformed equation;
the correction source subsequently applies the negative pressure projection. -/

noncomputable section

namespace EulerPacketCorrectionCoefficients

open Set ContinuousLinearMap EulerSmoothLimit EulerPacketPointJets
  EulerPacketCylinderField EulerMeanCoefficients EulerLiftedGradientSpace
  EulerAllOrderCorrectionData

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U)

def rawFrame (z : Domain) : Space →L[ℝ] Space :=
  D.F.field (D.clamp z.1) z.2.1

def rawFrameTime (z : Domain) : Space →L[ℝ] Space :=
  D.F₁.field (D.clamp z.1) z.2.1

def rawInverse (z : Domain) : Space →L[ℝ] Space :=
  D.FInv.field (D.clamp z.1) z.2.1

def frameCoefficient : MatrixCoefficient D.T (rawFrame D) where
  path := D.F.field
  orbit := D.F.translation_contDiff
  raw_eq t x θ := by simp only [rawFrame,EulerTransversePacketProvider.Data.clamp_coe]

def frameTimeCoefficient : MatrixCoefficient D.T (rawFrameTime D) where
  path := D.F₁.field
  orbit := D.F₁.translation_contDiff
  raw_eq t x θ := by simp only [rawFrameTime,EulerTransversePacketProvider.Data.clamp_coe]

def inverseCoefficient : MatrixCoefficient D.T (rawInverse D) where
  path := D.FInv.field
  orbit := D.FInv.translation_contDiff
  raw_eq t x θ := by simp only [rawInverse,EulerTransversePacketProvider.Data.clamp_coe]

def rawMetric (z : Domain) : Space →L[ℝ] Space :=
  (rawInverse D z).comp (rawInverse D z).adjoint

def rawInverseMetric (z : Domain) : Space →L[ℝ] Space :=
  (rawFrame D z).adjoint.comp (rawFrame D z)

def rawLinear (z : Domain) : Space →L[ℝ] Space :=
  (2 : ℝ) • (rawInverse D z).comp (rawFrameTime D z)

def rawQuadratic (κ : ℝ) (i : Fin 3) (z : Domain) : Space →L[ℝ] Space :=
  κ • (rawInverse D z).comp
    (fderiv ℝ (fun x => rawFrame D (z.1,(x,z.2.2))) z.2.1
      (EuclideanSpace.single i 1))

def metricCoefficient : MatrixCoefficient D.T (rawMetric D) :=
  (inverseCoefficient D).comp (inverseCoefficient D).adjoint

def inverseMetricCoefficient : MatrixCoefficient D.T (rawInverseMetric D) :=
  (frameCoefficient D).adjoint.comp (frameCoefficient D)

def linearCoefficient : MatrixCoefficient D.T (rawLinear D) :=
  ((inverseCoefficient D).comp (frameTimeCoefficient D)).smul 2

def quadraticCoefficient (κ : ℝ) (i : Fin 3) : MatrixCoefficient D.T (rawQuadratic D κ i) :=
  ((inverseCoefficient D).comp
    ((frameCoefficient D).spatialDerivative (EuclideanSpace.single i 1))).smul κ

@[simp] theorem metricCoefficient_apply (t : Icc (0 : ℝ) D.T) (x : Space) :
    (metricCoefficient D).path t x =
      (D.FInv.field t x).comp (D.FInv.field t x).adjoint := rfl

@[simp] theorem inverseMetricCoefficient_apply (t : Icc (0 : ℝ) D.T) (x : Space) :
    (inverseMetricCoefficient D).path t x =
      (D.F.field t x).adjoint.comp (D.F.field t x) := rfl

@[simp] theorem linearCoefficient_apply (t : Icc (0 : ℝ) D.T) (x : Space) :
    (linearCoefficient D).path t x =
      (2 : ℝ) • (D.FInv.field t x).comp (D.F₁.field t x) := rfl

theorem quadraticCoefficient_apply (κ : ℝ) (i : Fin 3)
    (t : Icc (0 : ℝ) D.T) (x : Space) :
    (quadraticCoefficient D κ i).path t x =
      κ • (D.FInv.field t x).comp
        (fderiv ℝ (D.F.field t : Space → Space →L[ℝ] Space) x
          (EuclideanSpace.single i 1)) := by
  change κ • (D.FInv.field t x).comp
    (((frameCoefficient D).spatialDerivative (EuclideanSpace.single i 1)).path t x) = _
  rw [MatrixCoefficient.spatialDerivative_path_apply]
  rfl

variable (P : ℝ) [Fact (0 < P)]

def metricTower : CoefficientTower P D.T :=
  (metricCoefficient D).toCoefficientTower P

def inverseMetricTower : CoefficientTower P D.T :=
  (inverseMetricCoefficient D).toCoefficientTower P

def linearTower : CoefficientTower P D.T :=
  (linearCoefficient D).toCoefficientTower P

def quadraticTower (κ : ℝ) (i : Fin 3) : CoefficientTower P D.T :=
  (quadraticCoefficient D κ i).toCoefficientTower P

@[simp] theorem metricTower_apply (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((metricTower D P).coefficient t).coefficient x =
      (D.FInv.field t x.1).comp (D.FInv.field t x.1).adjoint := rfl

@[simp] theorem inverseMetricTower_apply (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((inverseMetricTower D P).coefficient t).coefficient x =
      (D.F.field t x.1).adjoint.comp (D.F.field t x.1) := rfl

@[simp] theorem linearTower_apply (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((linearTower D P).coefficient t).coefficient x =
      (2 : ℝ) • (D.FInv.field t x.1).comp (D.F₁.field t x.1) := rfl

theorem quadraticTower_apply (κ : ℝ) (i : Fin 3)
    (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((quadraticTower D P κ i).coefficient t).coefficient x =
      κ • (D.FInv.field t x.1).comp
        (fderiv ℝ (D.F.field t : Space → Space →L[ℝ] Space) x.1
          (EuclideanSpace.single i 1)) :=
  quadraticCoefficient_apply D κ i t x.1

theorem metricTower_continuous :
    Continuous (fun t => ((metricTower D P).coefficient t).operator) :=
  MatrixCoefficient.toCoefficientTower_operator_continuous P (metricCoefficient D)

theorem inverseMetricTower_continuous :
    Continuous (fun t => ((inverseMetricTower D P).coefficient t).operator) :=
  MatrixCoefficient.toCoefficientTower_operator_continuous P (inverseMetricCoefficient D)

end EulerPacketCorrectionCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! The ordinary Euclidean cross product as an actual bounded linear operator. -/

noncomputable section

namespace EulerPacketCrossProduct

open EulerSmoothLimit InnerProductSpace Matrix WithLp

def cross (a b : Space) : Space := toLp 2 (crossProduct (ofLp a) (ofLp b))

theorem cross_norm_le (a b : Space) : ‖cross a b‖ ≤ ‖a‖*‖b‖ := by
  rw [cross, InnerProductGeometry.norm_ofLp_crossProduct]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Real.sin_le_one _)

def crossLinear (a : Space) : Space →ₗ[ℝ] Space where
  toFun := cross a
  map_add' b c := by simp [cross, map_add]
  map_smul' c b := by simp [cross, map_smul]

def crossLeft (a : Space) : Space →L[ℝ] Space :=
  (crossLinear a).mkContinuous ‖a‖ (cross_norm_le a)

theorem crossLeft_apply (a b : Space) : crossLeft a b=cross a b := rfl

theorem crossLeft_norm_le (a : Space) : ‖crossLeft a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (cross_norm_le a)

theorem dot_eq_inner (a b : Space) : ofLp a ⬝ᵥ ofLp b=⟪a,b⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm _ _

theorem cross_cross (m a : Space) :
    cross m (cross m a)=⟪m,a⟫_ℝ • m-‖m‖^2 • a := by
  simp only [cross, ofLp_toLp, cross_cross_eq_smul_sub_smul', toLp_sub, toLp_smul,
    toLp_ofLp, dot_eq_inner, real_inner_self_eq_norm_sq]

theorem cross_negative_normalized (m a : Space) (hm : m ≠ 0)
    (ha : ⟪m,a⟫_ℝ=0) : cross m (-((‖m‖^2)⁻¹) • cross m a)=a := by
  change crossLeft m (-((‖m‖^2)⁻¹) • cross m a)=a
  rw [map_smul, crossLeft_apply, cross_cross, ha, zero_smul, zero_sub, smul_neg,
    smul_smul]
  have hnorm : ‖m‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  simp only [neg_mul, inv_mul_cancel₀ hnorm, neg_smul, one_smul, neg_neg]

/-- Its normalization is exactly the linear map used inside the angular primitive for Q. -/
def potentialMultiplier (m : Space) : Space →L[ℝ] Space :=
  (-((‖m‖^2)⁻¹)) • crossLeft m

theorem potentialMultiplier_apply (m a : Space) :
    potentialMultiplier m a=(-((‖m‖^2)⁻¹)) • cross m a := rfl

theorem cross_potentialMultiplier (m a : Space) (hm : m ≠ 0)
    (ha : ⟪m,a⟫_ℝ=0) : cross m (potentialMultiplier m a)=a :=
  cross_negative_normalized m a hm ha

end EulerPacketCrossProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-! Smoothness and actual time differentiation of the normalized cross multiplier. -/

noncomputable section

namespace EulerPacketCrossProduct

open EulerSmoothLimit InnerProductSpace Matrix WithLp
open scoped ContDiff

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : AddCommGroup (Space →L[ℝ] Space) :=
  (inferInstance : NormedAddCommGroup (Space →L[ℝ] Space)).toAddCommGroup
private local instance : Module ℝ (Space →L[ℝ] Space) :=
  (inferInstance : NormedSpace ℝ (Space →L[ℝ] Space)).toModule
private local instance : TopologicalSpace (Space →L[ℝ] Space) :=
  (inferInstance : PseudoMetricSpace (Space →L[ℝ] Space)).toUniformSpace.toTopologicalSpace

def crossOperatorLinear : Space →ₗ[ℝ] (Space →L[ℝ] Space) where
  toFun := crossLeft
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro v
    simp [crossLeft_apply, cross, map_add]
  map_smul' r a := by
    apply ContinuousLinearMap.ext
    intro v
    simp [crossLeft_apply, cross, map_smul]

def crossOperator : Space →L[ℝ] (Space →L[ℝ] Space) :=
  crossOperatorLinear.mkContinuous 1 (fun a => by
    change ‖crossLeft a‖ ≤ 1*‖a‖
    simpa only [one_mul] using crossLeft_norm_le a)

@[simp] theorem crossOperator_apply (a : Space) : crossOperator a = crossLeft a := rfl

theorem potentialMultiplier_eq_inner (m : Space) :
    potentialMultiplier m = -((⟪m,m⟫_ℝ)⁻¹) • crossOperator m := by
  rw [real_inner_self_eq_norm_sq]
  rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem potentialMultiplier_contDiff (m : X → Space) (hm : ContDiff ℝ ∞ m)
    (hnz : ∀ x, m x ≠ 0) : ContDiff ℝ ∞ (fun x => potentialMultiplier (m x)) := by
  simp_rw [potentialMultiplier_eq_inner]
  exact ((hm.inner ℝ hm).inv (fun x => by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz x)))).neg.smul
    (crossOperator.contDiff.comp hm)

def potentialMultiplierDerivative (m mt : Space) : Space →L[ℝ] Space :=
  (2*⟪m,mt⟫_ℝ/(‖m‖^2)^2) • crossLeft m - ((‖m‖^2)⁻¹) • crossLeft mt

/-- The derivative formula is valid for a time curve on its actual time set. -/
theorem potentialMultiplier_hasDerivWithinAt (s : Set ℝ) (t : ℝ)
    (m : ℝ → Space) (mt : Space) (hm : HasDerivWithinAt m mt s t) (hnz : m t ≠ 0) :
    HasDerivWithinAt (fun r => potentialMultiplier (m r))
      (potentialMultiplierDerivative (m t) mt) s t := by
  have hnorm : HasDerivWithinAt (fun r => ‖m r‖^2) (2*⟪m t,mt⟫_ℝ) s t := by
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm mt (m t), ← two_mul] using hm.inner ℝ hm
  have hInv := hnorm.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hnz))
  have hcross : HasDerivWithinAt (fun r => crossLeft (m r)) (crossLeft mt) s t :=
    crossOperator.hasFDerivAt.comp_hasDerivWithinAt t hm
  have h := hInv.neg.smul hcross
  simpa only [potentialMultiplier, potentialMultiplierDerivative, Pi.neg_apply,
    Pi.inv_apply, Pi.smul_def', Pi.neg_def, neg_div, neg_neg, sub_eq_add_neg, neg_smul, add_comm] using h

end EulerPacketCrossProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-! The vector-potential multiplier is a fixed linear contraction of the normal functional. -/

noncomputable section

namespace EulerPacketCrossProduct

open EulerSmoothLimit EulerTransverseGramInverse InnerProductSpace

def normalVector : (Space →L[ℝ] ℝ) →L[ℝ] Space :=
  (ContinuousLinearMap.apply ℝ Space (1 : ℝ)).comp (realAdjoint (U := Space) (E := ℝ))

@[simp] theorem normalVector_apply (N : Space →L[ℝ] ℝ) : normalVector N = N.adjoint 1 := rfl

def normalPotentialMap : (Space →L[ℝ] ℝ) →L[ℝ] (Space →L[ℝ] Space) :=
  -(crossOperator.comp normalVector)

@[simp] theorem normalPotentialMap_apply (N : Space →L[ℝ] ℝ) :
    normalPotentialMap N = -crossLeft (N.adjoint 1) := rfl

theorem normalPotentialMap_norm : ‖normalPotentialMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro N
  simp only [normalPotentialMap_apply, norm_neg, one_mul]
  apply (crossLeft_norm_le (N.adjoint 1)).trans
  simpa only [norm_one, mul_one, LinearIsometryEquiv.norm_map] using N.adjoint.le_opNorm 1

theorem normalVector_eq (m : Space) (N : Space →L[ℝ] ℝ)
    (hN : ∀ v, N v=⟪m,v⟫_ℝ/(‖m‖^2)) : N.adjoint 1 = ((‖m‖^2)⁻¹) • m := by
  apply ext_inner_right ℝ
  intro v
  rw [N.adjoint_inner_left, real_inner_smul_left]
  rw [Real.inner_apply, one_mul, hN, div_eq_mul_inv, mul_comm]

/-- No additional inverse or derivative estimate is needed after constructing the normal functional. -/
theorem normalPotentialMap_eq (m : Space) (N : Space →L[ℝ] ℝ)
    (hN : ∀ v, N v=⟪m,v⟫_ℝ/(‖m‖^2)) : normalPotentialMap N = potentialMultiplier m := by
  change -(crossOperator (N.adjoint 1)) = potentialMultiplier m
  rw [normalVector_eq m N hN, map_smul, crossOperator_apply]
  apply ContinuousLinearMap.ext
  intro v
  change -(((‖m‖^2)⁻¹) • crossLeft m v) = (-((‖m‖^2)⁻¹)) • crossLeft m v
  exact (neg_smul _ _).symm

end EulerPacketCrossProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-! An inverse-free polynomial formula for the actual normal multiplier's time derivative. -/

noncomputable section

namespace EulerPacketCrossProduct

open ContinuousLinearMap InnerProductSpace EulerSmoothLimit

/-- Differentiate the normal functional using only itself and the normal's derivative column. -/
def normalTimeMap (N : Space →L[ℝ] ℝ) (Q₁ : ℝ →L[ℝ] Space) : Space →L[ℝ] ℝ :=
  (N.comp N.adjoint).comp Q₁.adjoint - (2 : ℝ) • (N.comp Q₁).comp N

theorem normalTimeMap_apply (m mt : Space) (N : Space →L[ℝ] ℝ) (hm : m ≠ 0)
    (hN : ∀ v, N v = ⟪m,v⟫_ℝ / ‖m‖^2) (v : Space) :
    normalTimeMap N (toSpanSingleton ℝ mt) v =
      ⟪mt,v⟫_ℝ / ‖m‖^2 - (2*⟪m,mt⟫_ℝ/(‖m‖^2)^2)*⟪m,v⟫_ℝ := by
  have hd : ‖m‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  have hNm : N m = 1 := by rw [hN, real_inner_self_eq_norm_sq, div_self hd]
  have hAdj (s : ℝ) : N.adjoint s = s • (((‖m‖^2)⁻¹) • m) := by
    calc
      N.adjoint s = N.adjoint (s • (1 : ℝ)) := by simp
      _ = s • N.adjoint 1 := map_smul N.adjoint s 1
      _ = _ := by rw [normalVector_eq m N hN]
  simp only [normalTimeMap, sub_apply, smul_apply, comp_apply, adjoint_toSpanSingleton,
    innerSL_apply_apply, toSpanSingleton_apply]
  rw [hAdj, map_smul, map_smul, hNm, map_smul, hN mt, hN v]
  simp only [smul_eq_mul, mul_one]
  field_simp

theorem normalTimeMap_vector (m mt : Space) (N : Space →L[ℝ] ℝ) (hm : m ≠ 0)
    (hN : ∀ v, N v = ⟪m,v⟫_ℝ / ‖m‖^2) :
    (normalTimeMap N (toSpanSingleton ℝ mt)).adjoint 1 =
      ((‖m‖^2)⁻¹) • mt - (2*⟪m,mt⟫_ℝ/(‖m‖^2)^2) • m := by
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left, Real.inner_apply, one_mul, normalTimeMap_apply m mt N hm hN]
  simp only [inner_sub_left, real_inner_smul_left, div_eq_mul_inv]
  ring

/-- This polynomial coefficient is exactly the derivative of −cross(m)/|m|². -/
theorem normalTimeMap_potential (m mt : Space) (N : Space →L[ℝ] ℝ) (hm : m ≠ 0)
    (hN : ∀ v, N v = ⟪m,v⟫_ℝ / ‖m‖^2) :
    normalPotentialMap (normalTimeMap N (toSpanSingleton ℝ mt)) =
      potentialMultiplierDerivative m mt := by
  change -crossOperator ((normalTimeMap N (toSpanSingleton ℝ mt)).adjoint 1) = _
  rw [normalTimeMap_vector m mt N hm hN, map_sub, map_smul, map_smul, neg_sub]
  rfl

end EulerPacketCrossProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine time derivatives of the inverse deformation and its transported normal. -/

noncomputable section

namespace EulerDeformationTime

open Set ContinuousLinearMap EulerSmoothLimit

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance

def inverseUnit (F G : Space →L[ℝ] Space)
    (hFG : F.comp G = ContinuousLinearMap.id ℝ Space)
    (hGF : G.comp F = ContinuousLinearMap.id ℝ Space) : (Space →L[ℝ] Space)ˣ where
  val := F
  inv := G
  val_inv := hFG
  inv_val := hGF

theorem inverse_hasDerivWithinAt (s : Set ℝ) (t : ℝ) (ht : t ∈ s)
    (F G : ℝ → Space →L[ℝ] Space) (F₁ : Space →L[ℝ] Space)
    (hFG : ∀ r ∈ s, (F r).comp (G r) = ContinuousLinearMap.id ℝ Space)
    (hGF : ∀ r ∈ s, (G r).comp (F r) = ContinuousLinearMap.id ℝ Space)
    (hF : HasDerivWithinAt F F₁ s t) :
    HasDerivWithinAt G (-((G t).comp (F₁.comp (G t)))) s t := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ)
    (inverseUnit (F t) (G t) (hFG t ht) (hGF t ht))).comp_hasDerivWithinAt t hF
  change HasDerivWithinAt (fun r => Ring.inverse (F r)) (-((G t).comp (F₁.comp (G t)))) s t at h
  apply h.congr_of_mem _ ht
  intro r hr
  exact (Ring.inverse_unit (inverseUnit (F r) (G r) (hFG r hr) (hGF r hr))).symm

/-- F_t=MF implies (F⁻¹)_t=−F⁻¹M on the same closed time set. -/
theorem inverse_strain_hasDerivWithinAt (s : Set ℝ) (t : ℝ) (ht : t ∈ s)
    (F G : ℝ → Space →L[ℝ] Space) (M : Space →L[ℝ] Space)
    (hFG : ∀ r ∈ s, (F r).comp (G r) = ContinuousLinearMap.id ℝ Space)
    (hGF : ∀ r ∈ s, (G r).comp (F r) = ContinuousLinearMap.id ℝ Space)
    (hF : HasDerivWithinAt F (M.comp (F t)) s t) :
    HasDerivWithinAt G (-((G t).comp M)) s t := by
  have h := inverse_hasDerivWithinAt s t ht F G (M.comp (F t)) hFG hGF hF
  rwa [ContinuousLinearMap.comp_assoc M (F t) (G t), hFG t ht, ContinuousLinearMap.comp_id] at h

def adjointVector (m₀ : Space) : (Space →L[ℝ] Space) →L[ℝ] Space :=
  (ContinuousLinearMap.apply ℝ Space m₀).comp
    (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
      : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space))

/-- The actual transported normal satisfies m_t=−M* m. -/
theorem normal_hasDerivWithinAt (s : Set ℝ) (t : ℝ) (ht : t ∈ s)
    (F G : ℝ → Space →L[ℝ] Space) (M : Space →L[ℝ] Space) (m₀ : Space)
    (hFG : ∀ r ∈ s, (F r).comp (G r) = ContinuousLinearMap.id ℝ Space)
    (hGF : ∀ r ∈ s, (G r).comp (F r) = ContinuousLinearMap.id ℝ Space)
    (hF : HasDerivWithinAt F (M.comp (F t)) s t) :
    HasDerivWithinAt (fun r => (G r).adjoint m₀) (-(M.adjoint ((G t).adjoint m₀))) s t := by
  have h := (adjointVector m₀).hasFDerivAt.comp_hasDerivWithinAt t
    (inverse_strain_hasDerivWithinAt s t ht F G M hFG hGF hF)
  convert h using 1 <;> try rfl
  change -(M.adjoint ((G t).adjoint m₀)) = (-((G t).comp M)).adjoint m₀
  simp only [map_neg, adjoint_comp, neg_apply, comp_apply]

end EulerDeformationTime
end
end EulerChunkUnit


