-- Prove2me | Definitions.hex_be.hex_e8.Def_EulerChunk3641_011a
-- name    : EulerChunk3641_011a
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:30:59.747575+00:00
-- url     : https://prove2.me/theorems/bee8060a-ec8c-5289-aef5-56bebfd691e7
-- title:
--   Euler chunk 011a (seq11)
-- statement:
--   Euler chunk 011a, the next block in the Euler comparator sequence after 010g: multilinear / measure-theoretic estimates following the established staged handoff under handoffs/euler/011a. Formalization note: staged handoff, sandbox lake build OK wall 25.0s (imports narrowed 52->19, predecessor 010g only plus 18 Mathlib); the chunk imports Def_EulerChunk3641_010g.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/011a/chunk_011a.lean (gate run118).

import Definitions.hex_36.hex_c7.Def_EulerChunk3641_010g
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

/-! The potential time coefficient from an actual continuous, translation-smooth normal derivative path. -/

noncomputable section

namespace EulerSourcePotentialCoefficient

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerSourceNormalCoefficient
  EulerPacketCrossProduct EulerOperatorGevreyCalculus EulerGevrey EulerVolterraConvolution
open scoped ContDiff BoundedContinuousFunction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (Space →ᵇ Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space) := inferInstance
private local instance : NormedAddCommGroup (ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →ᵇ Space) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →ᵇ Space) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →ᵇ ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →ᵇ ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup NormalField := inferInstance
private local instance : NormedSpace ℝ NormalField := inferInstance
private local instance : NormedAddCommGroup C(K,NormalField) := inferInstance
private local instance : NormedSpace ℝ C(K,NormalField) := inferInstance
private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup PotentialField := inferInstance
private local instance : NormedSpace ℝ PotentialField := inferInstance
private local instance : NormedAddCommGroup C(K,PotentialField) := inferInstance
private local instance : NormedSpace ℝ C(K,PotentialField) := inferInstance

def columnPath : C(K,Space →ᵇ Space) →L[ℝ] C(K,Space →ᵇ ℝ →L[ℝ] Space) :=
  mapCoefficientPath (ContinuousLinearMap.toSpanSingletonLIE ℝ Space).toLinearIsometry.toContinuousLinearMap

theorem columnPath_norm : ‖columnPath (K := K)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg A)).mpr
  intro y
  change ‖(ContinuousLinearMap.toSpanSingletonLIE ℝ Space) (A t y)‖ ≤ ‖A‖
  rw [LinearIsometryEquiv.norm_map]
  exact ((A t).norm_coe_le_norm y).trans (A.norm_coe_le_norm t)

omit [CompactSpace K] in
theorem columnPath_translation (A : C(K,Space →ᵇ Space)) (a : Space) :
    translateCoefficientPath (columnPath A) a = columnPath (translateCoefficientPath A a) := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro y
  rfl

section Coefficient

variable (m : SmoothCoefficientPath K Space) (m₁ : C(K,Space →ᵇ Space))
  (c : ℝ) (hc : 0 < c) (hm : ∀ t y, c ≤ ‖m.field t y‖^2)

def potentialTimePath : C(K,PotentialField) :=
  potentialPathMap (timeNormalPath (normalFunctional m c hc hm) (columnPath m₁))

theorem potentialTimePath_apply (t : K) (y : Space) :
    potentialTimePath m m₁ c hc hm t y = potentialMultiplierDerivative (m.field t y) (m₁ t y) := by
  have hn : m.field t y ≠ 0 := by
    intro hz
    have h := hm t y
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    linarith
  exact normalTimeMap_potential (m.field t y) (m₁ t y)
    (normalFunctional m c hc hm t y) hn (normalFunctional_apply m c hc hm t y)

theorem potentialTimePath_translation :
    translateCoefficientPath (potentialTimePath m m₁ c hc hm) = fun a =>
      potentialPathMap (timeNormalPath (translateCoefficientPath (normalFunctional m c hc hm) a)
        (columnPath (translateCoefficientPath m₁ a))) := by
  funext a
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro y
  rfl

theorem potentialTimePath_orbit (h₁ : ContDiff ℝ ∞ (translateCoefficientPath m₁)) :
    ContDiff ℝ ∞ (translateCoefficientPath (potentialTimePath m m₁ c hc hm)) := by
  rw [potentialTimePath_translation]
  have hcol := (columnPath (K := K)).contDiff.comp h₁
  have h := timeNormalPath_contDiff _ _ (normalFunctional_translation_contDiff m c hc hm) hcol
  exact (potentialPathMap (K := K)).contDiff.comp h

theorem potentialTimePath_bound (h₁ : ContDiff ℝ ∞ (translateCoefficientPath m₁))
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbN : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath (normalFunctional m c hc hm)) a‖ ≤
      C*majorant R 0 n)
    (hb₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath m₁) a‖ ≤ D*majorant R 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (potentialTimePath m m₁ c hc hm)) a‖ ≤
      (27*C^2*D)*majorant R 0 n := by
  rw [potentialTimePath_translation]
  have hcol := (columnPath (K := K)).contDiff.comp h₁
  have hbcol := contraction_bound (columnPath (K := K)) columnPath_norm
    (translateCoefficientPath m₁) h₁ R D hR hD 0 hb₁
  have h := timeNormalPath_contDiff _ _ (normalFunctional_translation_contDiff m c hc hm) hcol
  exact contraction_bound (potentialPathMap (K := K)) potentialPathMap_norm _ h
    R (27*C^2*D) hR (by positivity) 0
    (timeNormalPath_bound _ _ (normalFunctional_translation_contDiff m c hc hm)
      hcol R C D hR hC hD hbN hbcol) n a

end Coefficient

section Time

variable (T : ℝ) (hT : 0 ≤ T) (m : SmoothCoefficientPath (Icc (0 : ℝ) T) Space)
  (m₁ : C(Icc (0 : ℝ) T,Space →ᵇ Space))
  (c : ℝ) (hc : 0 < c) (hm : ∀ t y, c ≤ ‖m.field t y‖^2)
  (hmt : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Space,
    HasDerivWithinAt (fun r => extendPath T hT m.field r y)
      (extendPath T hT m₁ t y) (Icc (0 : ℝ) T) t)

include hmt in
theorem potentialTimePath_hasDerivWithinAt (t : Icc (0 : ℝ) T) (y : Space) :
    HasDerivWithinAt (fun r => extendPath T hT (potentialCoefficient m c hc hm) r y)
      (potentialTimePath m m₁ c hc hm t y) (Icc (0 : ℝ) T) t := by
  have hn : extendPath T hT m.field t y ≠ 0 := by
    change m.field (projIcc 0 T hT t) y ≠ 0
    rw [projIcc_of_mem hT t.property]
    intro hz
    have h := hm t y
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    linarith
  have h := potentialMultiplier_hasDerivWithinAt (Icc (0 : ℝ) T) t
    (fun r => extendPath T hT m.field r y) (extendPath T hT m₁ t y) (hmt t t.property y) hn
  convert h using 1 <;> try rfl
  · funext r
    exact potentialCoefficient_apply m c hc hm (projIcc 0 T hT r) y
  · rw [potentialTimePath_apply]
    change potentialMultiplierDerivative (m.field t y) (m₁ t y) =
      potentialMultiplierDerivative (m.field (projIcc 0 T hT t) y) (m₁ (projIcc 0 T hT t) y)
    rw [projIcc_of_mem hT t.property]

end Time
end EulerSourcePotentialCoefficient
end
end EulerChunkUnit

section EulerChunkUnit

/-! Time identities derived from the source deformation data, including the actual inverse and normal paths. -/

noncomputable section

namespace EulerTransversePacketProvider.Data

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerTransverseBoundedFrame EulerBoundedFieldCalculus EulerOperatorGevreyCalculus
  EulerGevrey EulerSourcePotentialCoefficient EulerVolterraConvolution
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,Space →ᵇ Space) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,Space →ᵇ Space) := inferInstance

/-- The derivative of the inverse is constructed from the original fields. -/
def inverseDerivative : C(Icc (0 : ℝ) D.T,Space →ᵇ Space →L[ℝ] Space) :=
  -pathCompositionMap D.FInv.field D.M.field

/-- The derivative of the transported normal is the fixed adjoint-vector map of that path. -/
def normalDerivative : C(Icc (0 : ℝ) D.T,Space →ᵇ Space) :=
  mapCoefficientPath (normalMap D.m₀) D.inverseDerivative

@[simp] theorem inverseDerivative_apply (t : Icc (0 : ℝ) D.T) (x : Space) :
    D.inverseDerivative t x = -((D.FInv.field t x).comp (D.M.field t x)) := rfl

@[simp] theorem normalDerivative_apply (t : Icc (0 : ℝ) D.T) (x : Space) :
    D.normalDerivative t x = -((D.M.field t x).adjoint (D.normal.field t x)) := by
  change (-((D.FInv.field t x).comp (D.M.field t x))).adjoint D.m₀ =
    -((D.M.field t x).adjoint ((D.FInv.field t x).adjoint D.m₀))
  simp only [map_neg, adjoint_comp, neg_apply, comp_apply]

/-- No differentiability of F⁻¹ is assumed: it follows from the actual inverse identities and F_t=MF. -/
theorem inverse_hasDerivWithinAt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) (x : Space) :
    HasDerivWithinAt (fun r => extendPath D.T D.T_pos.le D.FInv.field r x)
      (extendPath D.T D.T_pos.le D.inverseDerivative t x) (Icc (0 : ℝ) D.T) t := by
  have hFG (r : ℝ) (_hr : r ∈ Icc (0 : ℝ) D.T) :
      (extendPath D.T D.T_pos.le D.F.field r x).comp
        (extendPath D.T D.T_pos.le D.FInv.field r x) = ContinuousLinearMap.id ℝ Space := by
    apply ContinuousLinearMap.ext
    intro v
    exact D.inverse_right (projIcc 0 D.T D.T_pos.le r) x v
  have hGF (r : ℝ) (_hr : r ∈ Icc (0 : ℝ) D.T) :
      (extendPath D.T D.T_pos.le D.FInv.field r x).comp
        (extendPath D.T D.T_pos.le D.F.field r x) = ContinuousLinearMap.id ℝ Space := by
    apply ContinuousLinearMap.ext
    intro v
    exact D.inverse_left (projIcc 0 D.T D.T_pos.le r) x v
  have hF₁ : extendPath D.T D.T_pos.le D.F₁.field t x =
      (extendPath D.T D.T_pos.le D.M.field t x).comp
        (extendPath D.T D.T_pos.le D.F.field t x) := by
    apply ContinuousLinearMap.ext
    intro v
    exact D.strain_equation (projIcc 0 D.T D.T_pos.le t) x v
  have hF := D.frame_time t ht x
  rw [hF₁] at hF
  exact EulerDeformationTime.inverse_strain_hasDerivWithinAt (Icc (0 : ℝ) D.T) t ht
    (fun r => extendPath D.T D.T_pos.le D.F.field r x)
    (fun r => extendPath D.T D.T_pos.le D.FInv.field r x)
    (extendPath D.T D.T_pos.le D.M.field t x) hFG hGF hF

theorem normal_hasDerivWithinAt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) (x : Space) :
    HasDerivWithinAt (fun r => extendPath D.T D.T_pos.le D.normal.field r x)
      (extendPath D.T D.T_pos.le D.normalDerivative t x) (Icc (0 : ℝ) D.T) t := by
  exact (normalMap D.m₀).hasFDerivAt.comp_hasDerivWithinAt t
    (D.inverse_hasDerivWithinAt t ht x)

theorem inverseDerivative_translation :
    translateCoefficientPath D.inverseDerivative = fun a =>
      -pathCompositionMap (translateCoefficientPath D.FInv.field a)
        (translateCoefficientPath D.M.field a) := by
  funext a
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  rfl

theorem normalDerivative_translation :
    translateCoefficientPath D.normalDerivative = fun a =>
      mapCoefficientPath (normalMap D.m₀) (translateCoefficientPath D.inverseDerivative a) := by
  funext a
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  rfl

theorem inverseDerivative_orbit : ContDiff ℝ ∞ (translateCoefficientPath D.inverseDerivative) := by
  rw [D.inverseDerivative_translation]
  exact (pathComposition_contDiff _ _ D.FInv.translation_contDiff D.M.translation_contDiff).neg

theorem normalDerivative_orbit : ContDiff ℝ ∞ (translateCoefficientPath D.normalDerivative) := by
  rw [D.normalDerivative_translation]
  exact (mapCoefficientPath (K := Icc (0 : ℝ) D.T) (normalMap D.m₀)).contDiff.comp
    D.inverseDerivative_orbit

theorem normalPathMap_norm :
    ‖mapCoefficientPath (K := Icc (0 : ℝ) D.T) (normalMap D.m₀)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg A)).mpr
  intro x
  change ‖normalMap D.m₀ (A t x)‖ ≤ ‖A‖
  calc
    _ ≤ ‖normalMap D.m₀‖ * ‖A t x‖ := (normalMap D.m₀).le_opNorm _
    _ ≤ 1 * ‖A t x‖ := mul_le_mul_of_nonneg_right (normalMap_norm D.m₀ D.m₀_unit) (norm_nonneg _)
    _ ≤ ‖A‖ := by simpa only [one_mul] using ((A t).norm_coe_le_norm x).trans (A.norm_coe_le_norm t)

theorem inverseDerivative_bound (R CI CM : ℝ) (hR : 0 ≤ R) (hCI : 0 ≤ CI) (hCM : 0 ≤ CM)
    (hI : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤ CI*majorant R 0 n)
    (hM : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.M.field) a‖ ≤ CM*majorant R 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤ (3*CI*CM)*majorant R 0 n := by
  rw [D.inverseDerivative_translation]
  exact neg_bound _ R (3*CI*CM) 0
    (pathComposition_bound _ _ D.FInv.translation_contDiff D.M.translation_contDiff
      R CI CM hR hCI hCM 0 0 hI hM) n a

theorem normalDerivative_bound (R CI CM : ℝ) (hR : 0 ≤ R) (hCI : 0 ≤ CI) (hCM : 0 ≤ CM)
    (hI : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤ CI*majorant R 0 n)
    (hM : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.M.field) a‖ ≤ CM*majorant R 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath D.normalDerivative) a‖ ≤ (3*CI*CM)*majorant R 0 n := by
  rw [D.normalDerivative_translation]
  exact contraction_bound (mapCoefficientPath (K := Icc (0 : ℝ) D.T) (normalMap D.m₀))
    D.normalPathMap_norm _ D.inverseDerivative_orbit R (3*CI*CM) hR (by positivity) 0
    (D.inverseDerivative_bound R CI CM hR hCI hCM hI hM) n a

/-- The actual time coefficient for the periodic-potential multiplier. -/
def potentialDerivative : C(Icc (0 : ℝ) D.T,PotentialField) :=
  potentialTimePath D.normal D.normalDerivative D.normalLower D.normalLower_pos D.normal_lower

theorem potentialDerivative_orbit : ContDiff ℝ ∞ (translateCoefficientPath D.potentialDerivative) :=
  potentialTimePath_orbit D.normal D.normalDerivative D.normalLower D.normalLower_pos D.normal_lower
    D.normalDerivative_orbit

theorem potential_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) (x : Space) :
    HasDerivWithinAt (fun r => extendPath D.T D.T_pos.le
      (potentialCoefficient D.normal D.normalLower D.normalLower_pos D.normal_lower) r x)
      (D.potentialDerivative t x) (Icc (0 : ℝ) D.T) t := by
  convert potentialTimePath_hasDerivWithinAt D.T D.T_pos.le D.normal D.normalDerivative
    D.normalLower D.normalLower_pos D.normal_lower D.normal_hasDerivWithinAt t x using 1
  dsimp only [potentialDerivative]

end EulerTransversePacketProvider.Data
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine time and spatial derivatives of z = k F⁻¹ W.  The inverse
derivative is derived from the prescribed deformation, including at the
endpoints of the actual time interval. -/

noncomputable section

namespace EulerPacketCoordinates

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerPacketPointJets EulerPacketProfileRecursion EulerPacketCylinderField
  EulerPacketCorrectionCoefficients EulerTransversePacketProvider
  EulerVolterraConvolution EulerLpCylinderRectangular
open scoped ContDiff

private local instance : NormedAddCommGroup Space := inferInstance
private local instance : NormedSpace ℝ Space := inferInstance

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U)

def coordinate (k : ℝ) (W : VectorField) : VectorField :=
  fun z => k • rawInverse D z (W z)

def inverseTime (z : Domain) : Space →L[ℝ] Space :=
  D.inverseDerivative (D.clamp z.1) z.2.1

def inverseTimeCoefficient : MatrixCoefficient D.T (inverseTime D) where
  path := D.inverseDerivative
  orbit := D.inverseDerivative_orbit
  raw_eq t x θ := by simp only [inverseTime,Data.clamp_coe]

def coordinateTime (k : ℝ) (W Wt : VectorField) : VectorField :=
  fun z => k • (inverseTime D z (W z) + rawInverse D z (Wt z))

theorem coordinateTime_formula (k : ℝ) (W Wt : VectorField) (z : Domain) :
    coordinateTime D k W Wt z =
      k • (rawInverse D z (Wt z) - rawInverse D z (D.strain z (W z))) := by
  change k • (-rawInverse D z (D.strain z (W z)) + rawInverse D z (Wt z)) = _
  congr 1
  abel

theorem frame_coordinate (k : ℝ) (W : VectorField) (z : Domain) :
    rawFrame D z (coordinate D k W z) = k • W z := by
  simp only [coordinate,rawFrame,rawInverse,map_smul,D.inverse_right]

theorem reconstruct (k : ℝ) (hk : k ≠ 0) (W : VectorField) (z : Domain) :
    W z = k⁻¹ • rawFrame D z (coordinate D k W z) := by
  rw [frame_coordinate,smul_smul,inv_mul_cancel₀ hk,one_smul]

theorem normal_coordinate (k : ℝ) (W : VectorField) (z : Domain) :
    ⟪D.m₀,coordinate D k W z⟫_ℝ = k*⟪D.normalField z,W z⟫_ℝ := by
  change ⟪D.m₀,k • rawInverse D z (W z)⟫_ℝ =
    k*⟪(rawInverse D z).adjoint D.m₀,W z⟫_ℝ
  rw [inner_smul_right,adjoint_inner_left]

theorem coordinate_hasDerivWithinAt (k : ℝ) (W Wt : VectorField)
    (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ)
    (hW : HasDerivWithinAt (fun r => W (r,(x,θ))) (Wt (t,(x,θ)))
      (Icc (0 : ℝ) D.T) t) :
    HasDerivWithinAt (fun r => coordinate D k W (r,(x,θ)))
      (coordinateTime D k W Wt (t,(x,θ))) (Icc (0 : ℝ) D.T) t := by
  have hi := D.inverse_hasDerivWithinAt t t.property x
  have h := (hi.clm_apply hW).const_smul k
  convert! h using 1

theorem coordinate_derivWithin (k : ℝ) (W Wt : VectorField)
    (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ)
    (hW : HasDerivWithinAt (fun r => W (r,(x,θ))) (Wt (t,(x,θ)))
      (Icc (0 : ℝ) D.T) t) :
    derivWithin (fun r => coordinate D k W (r,(x,θ))) (Icc (0 : ℝ) D.T) t =
      coordinateTime D k W Wt (t,(x,θ)) :=
  (coordinate_hasDerivWithinAt D k W Wt t x θ hW).derivWithin
    ((uniqueDiffOn_Icc D.T_pos) _ t.property)

section Fields

variable {P : ℝ} [Fact (0 < P)] {W Wt : VectorField}
  (G : Field P D.T W) (Gt : Field P D.T Wt)

def coordinateField (k : ℝ) : Field P D.T (coordinate D k W) :=
  ((inverseCoefficient D).multiply G).smul k

def coordinateTimeField (k : ℝ) : Field P D.T (coordinateTime D k W Wt) :=
  (((inverseTimeCoefficient D).multiply G).add ((inverseCoefficient D).multiply Gt)).smul k

theorem coordinateField_time (k : ℝ) (hW : TimeDerivative D.T_pos.le G Gt) :
    TimeDerivative D.T_pos.le (coordinateField D G k) (coordinateTimeField D G Gt k) := by
  intro t
  have h := (fullProduct_hasDerivWithinAt P D.T D.T_pos.le D.FInv.field D.inverseDerivative
    D.inverse_hasDerivWithinAt G.path Gt.path hW t).const_smul k
  exact h

include G in
theorem coordinate_smooth (k : ℝ) (t : Icc (0 : ℝ) D.T) :
    ContDiff ℝ ∞ (fun y : SpatialDomain => coordinate D k W (t,y)) :=
  (coordinateField D G k).raw_smooth t

include G in
theorem normalized_spatial_derivative (k : ℝ) (hk : k ≠ 0)
    (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) (v : SpatialDomain) :
    k • rawInverse D (t,(x,θ)) (fderiv ℝ (fun y => W (t,y)) (x,θ) v) =
      rawInverse D (t,(x,θ))
        (fderiv ℝ (D.F.field t : Space → Space →L[ℝ] Space) x v.1
          (coordinate D k W (t,(x,θ)))) +
        fderiv ℝ (fun y => coordinate D k W (t,y)) (x,θ) v := by
  have hfst : HasFDerivAt (fun y : SpatialDomain => y.1) (fst ℝ Space ℝ) (x,θ) :=
    hasFDerivAt_fst
  have hF := ((D.F.smooth t).differentiable (by simp) x).hasFDerivAt.comp (x,θ) hfst
  have hZ := ((coordinate_smooth D G k t).differentiable (by simp) (x,θ)).hasFDerivAt
  have h := (hF.clm_apply hZ).const_smul k⁻¹
  have he : (fun y : SpatialDomain => W (t,y)) =
      fun y => k⁻¹ • D.F.field t y.1 (coordinate D k W (t,y)) := by
    funext y
    simpa only [rawFrame,Data.clamp_coe] using reconstruct D k hk W (t,y)
  have hh : fderiv ℝ (fun y : SpatialDomain =>
      k⁻¹ • D.F.field t y.1 (coordinate D k W (t,y))) (x,θ) =
      k⁻¹ • ((D.F.field t x).comp
        (fderiv ℝ (fun y => coordinate D k W (t,y)) (x,θ)) +
        ((fderiv ℝ (D.F.field t : Space → Space →L[ℝ] Space) x).comp
          (fst ℝ Space ℝ)).flip (coordinate D k W (t,(x,θ)))) := by
    convert! h.fderiv using 1
  rw [he,hh]
  simp only [smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,rawInverse,Data.clamp_coe,map_smul,map_add,
    D.inverse_left,smul_smul,mul_inv_cancel₀ hk,one_smul]
  abel

end Fields
end EulerPacketCoordinates
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Literal spatial parts of the packet jets

The nonlinear terms use the value and spatial/angular part of each jet.
These are reconstructed from actual raw-path witnesses and finite sums.
-/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

structure SpatialJetField (P T : ℝ) [Fact (0 < P)] (J : Domain → VectorJet) where
  raw : VectorField
  field : Field P T raw
  value_eq : ∀ (t : Icc (0 : ℝ) T) x θ, (J (t,(x,θ))).1 = raw (t,(x,θ))
  spatial_eq : ∀ (t : Icc (0 : ℝ) T) x θ (v : SpatialDomain),
    (J (t,(x,θ))).2 (0,v) = fderiv ℝ (fun y => raw (t,y)) (x,θ) v

namespace SpatialJetField

variable {P T : ℝ} [Fact (0 < P)] {J K J' : Domain → VectorJet}

def ofField {raw : VectorField} (s : Set ℝ) (G : Field P T raw) :
    SpatialJetField P T (slicedJet s raw) where
  raw := raw
  field := G
  value_eq _ _ _ := rfl
  spatial_eq t x θ v := by
    change joinDerivative _ _ (0,v) = _
    simp only [joinDerivative_apply,zero_smul,zero_add]

def zero (P T : ℝ) [Fact (0 < P)] : SpatialJetField P T (0 : Domain → VectorJet) where
  raw := 0
  field := Field.zero P T
  value_eq _ _ _ := rfl
  spatial_eq t x θ v := by simp

def congr (G : SpatialJetField P T J)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, J' (t,(x,θ)) = J (t,(x,θ))) : SpatialJetField P T J' where
  raw := G.raw
  field := G.field
  value_eq t x θ := by rw [he]; exact G.value_eq t x θ
  spatial_eq t x θ v := by rw [he]; exact G.spatial_eq t x θ v

def add (G : SpatialJetField P T J) (H : SpatialJetField P T K) : SpatialJetField P T (J+K) where
  raw := G.raw+H.raw
  field := G.field.add H.field
  value_eq t x θ := by
    change (J (t,(x,θ))).1+(K (t,(x,θ))).1 = G.raw (t,(x,θ))+H.raw (t,(x,θ))
    rw [G.value_eq,H.value_eq]
  spatial_eq t x θ v := by
    change (J (t,(x,θ))).2 (0,v)+(K (t,(x,θ))).2 (0,v) =
      fderiv ℝ (fun y => G.raw (t,y)+H.raw (t,y)) (x,θ) v
    rw [G.spatial_eq,H.spatial_eq,fderiv_fun_add
      ((G.field.raw_smooth t).differentiable (by simp) (x,θ))
      ((H.field.raw_smooth t).differentiable (by simp) (x,θ))]
    rfl

end SpatialJetField
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual raw slow and normal-weighted angular advection on cylinder-path witnesses. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerCylinderPathProduct
  EulerCylinderScalarPrimitive EulerMeanCoefficients EulerMetricTransport
  EulerLiftedWeakDerivative EulerCylinderSobolev EulerPacketProfileRecursion
open scoped ContDiff BoundedContinuousFunction

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

/-- Embed the actual normal component into a fixed unit vector. -/
def normalComponentMap : Space →L[ℝ] Space →L[ℝ] Space :=
  ((ContinuousLinearMap.compL ℝ Space ℝ Space) scalarEmbed).comp
    (toDual ℝ Space).toContinuousLinearMap

@[simp] theorem normalComponentMap_apply (m v : Space) :
    normalComponentMap m v = scalarEmbed (inner ℝ m v) := rfl

@[simp] theorem normalComponentMap_project (m v : Space) :
    scalarProject (normalComponentMap m v) = inner ℝ m v := by
  rw [normalComponentMap_apply,project_embed]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def normalComponentPath (N : C(K,Space →ᵇ Space)) : C(K,Space →ᵇ Space →L[ℝ] Space) :=
  mapCoefficientPath normalComponentMap N

theorem normalComponentPath_orbit (N : C(K,Space →ᵇ Space))
    (hN : ContDiff ℝ ∞ (translateCoefficientPath N)) :
    ContDiff ℝ ∞ (translateCoefficientPath (normalComponentPath N)) := by
  have he : translateCoefficientPath (normalComponentPath N) =
      (mapCoefficientPath normalComponentMap) ∘ translateCoefficientPath N := by
    funext a
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  rw [he]
  exact (mapCoefficientPath (K := K) normalComponentMap).contDiff.comp hN

namespace Field

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}

/-- Spatial transport expressed directly in the full raw covering derivative. -/
def spatialTransport (G : Field P T raw) (H : Field P T raw') :
    Field P T (fun z => fderiv ℝ (fun y => raw' (z.1,y)) z.2 (raw z,0)) where
  path := advectionPath P G.path H.path G.orbit H.orbit
  orbit := advectionPath_orbit P G.path H.path G.orbit H.orbit
  raw_eq t x θ := by
    rw [H.raw_fderiv,G.raw_eq]
    exact (pointField_advectionPath P G.path H.path G.orbit H.orbit t (x,(θ : AddCircle P))).symm

/-- The normal factor is a real coefficient operation; no L² integrability of the normal itself is needed. -/
def angularTransport (G : Field P T raw) (H : Field P T raw')
    (N : C(Icc (0 : ℝ) T,Space →ᵇ Space))
    (hN : ContDiff ℝ ∞ (translateCoefficientPath N)) (m : VectorField)
    (hm : ∀ (t : Icc (0 : ℝ) T) x θ, m (t,(x,θ)) = N t x) :
    Field P T (fun z => inner ℝ (m z) (raw z) •
      fderiv ℝ (fun y => raw' (z.1,y)) z.2 (0,1)) := by
  let NG := G.multiply (normalComponentPath N) (normalComponentPath_orbit N hN)
    (fun z => normalComponentMap (m z)) (fun t x θ => by rw [hm]; rfl)
  let Q := NG.scalarProduct (H.derivative 0) scalarProject (le_of_eq scalarProject_norm)
  exact Q.congr (fun t x θ => by
    simp only [normalComponentMap_project, standardDirection_zero])

end Field
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal linear, pressure and nonlinear jet expressions have actual cylinder-path witnesses. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

namespace SpatialJetField

variable {P T : ℝ} [Fact (0 < P)] {J K : Domain → VectorJet}

def slowAdvection {inverse : Domain → Space →L[ℝ] Space}
    (A : MatrixCoefficient T inverse) (G : SpatialJetField P T J) (H : SpatialJetField P T K) :
    Field P T (fun z => EulerPacketPointJets.slowAdvection (inverse z) (J z) (K z)) :=
  ((A.multiply G.field).spatialTransport H.field).congr (fun t x θ => by
    change (K (t,(x,θ))).2 (spatialInjection (inverse (t,(x,θ)) (J (t,(x,θ))).1)) =
      fderiv ℝ (fun y => H.raw (t,y)) (x,θ) (inverse (t,(x,θ)) (G.raw (t,(x,θ))),0)
    rw [G.value_eq]
    exact H.spatial_eq t x θ (inverse (t,(x,θ)) (G.raw (t,(x,θ))),0))

def fastAdvection {normal : VectorField} (N : VectorCoefficient T normal)
    (G : SpatialJetField P T J) (H : SpatialJetField P T K) :
    Field P T (fun z => EulerPacketPointJets.fastAdvection (normal z) (J z) (K z)) :=
  (G.field.angularTransport H.field N.path N.orbit normal N.raw_eq).congr (fun t x θ => by
    change inner ℝ (normal (t,(x,θ))) (J (t,(x,θ))).1 • (K (t,(x,θ))).2 angleDirection =
      inner ℝ (normal (t,(x,θ))) (G.raw (t,(x,θ))) •
        fderiv ℝ (fun y => H.raw (t,y)) (x,θ) (0,1)
    rw [G.value_eq]
    exact congrArg (inner ℝ (normal (t,(x,θ))) (G.raw (t,(x,θ))) • ·)
      (H.spatial_eq t x θ (0,1)))

end SpatialJetField

/-- The actual spatial pressure gradient encoded by the pressure-only jet. -/
def pressureGradient (p : ScalarField) : VectorField := fun z =>
  (toDual ℝ Space).symm ((pressureJet p z).2.comp spatialInjection)

namespace Field

variable {P T : ℝ} [Fact (0 < P)]

def slowPressure {inverse : Domain → Space →L[ℝ] Space}
    (A : MatrixCoefficient T inverse) (p : ScalarField) (G : Field P T (pressureGradient p)) :
    Field P T (fun z => EulerPacketPointJets.slowPressure (inverse z) (pressureJet p z)) :=
  (A.adjoint.multiply G).congr (fun _ _ _ => rfl)

/-- The linear time term uses a genuine L² time derivative of the old corrector. -/
def linearPart {strain : Domain → Space →L[ℝ] Space}
    (A : MatrixCoefficient T strain) {raw raw_t : VectorField}
    (G : Field P T raw) (H : Field P T raw_t) (hT : 0 < T)
    (hd : TimeDerivative hT.le G H) (s : Set ℝ) (hs : s = Icc (0 : ℝ) T) :
    Field P T (fun z => EulerPacketPointJets.linearPart (strain z) (slicedJet s raw z)) :=
  (H.add (A.multiply G)).congr (fun t x θ => by
    change (slicedJet s raw (t,(x,θ))).2 timeDirection + strain (t,(x,θ)) (raw (t,(x,θ))) =
      raw_t (t,(x,θ)) + strain (t,(x,θ)) (raw (t,(x,θ)))
    rw [hs,G.slicedJet_temporal hT H hd])

end Field
end EulerPacketCylinderField
end
end EulerChunkUnit


