-- Prove2me | Definitions.hex_5d.hex_ac.Def_EulerChunk3641_010fa
-- name    : EulerChunk3641_010fa
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:20:59.22955+00:00
-- url     : https://prove2.me/theorems/5dac9dda-1b3f-5c16-9926-defb239eb4a2
-- title:
--   Euler chunk 010fa
-- statement:
--   Chunk 010fa seq8 after 010eb per POST-SEQUENCE.md row 67 (NOT 010ec; no 010ec row/dir exists; verified myself). Predecessor Euler010eb job a2d323d6 PUBLISHED theorem a6b37d9f-31f3-5469-b16b-1eb298114d03 this run (COMPILING run110); metadata STAGED-VERIFIED-NARROWED-REPOINTED-010bb_f2 sandbox lake build OK wall 55s; L1 import Definitions.Def_EulerChunk3641_010eb (gate verified); 0 bans; stripped name EulerChunk3641_010fa.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/010fa/chunk_010fa.lean (gate run111).

import Definitions.hex_a6.hex_b3.Def_EulerChunk3641_010eb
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

/-! The literal vector-potential multiplier inherits the source normal coefficient bounds. -/

noncomputable section

namespace EulerSourcePotentialCoefficient

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerPacketCrossProduct
  EulerSourceNormalCoefficient EulerSourceForwardCoefficient EulerTimeLpGramGevrey EulerGevrey
open scoped BoundedContinuousFunction ContDiff

abbrev NormalField := Space →ᵇ (Space →L[ℝ] ℝ)
abbrev PotentialField := Space →ᵇ (Space →L[ℝ] Space)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup NormalField := inferInstance
private local instance : NormedSpace ℝ NormalField := inferInstance
private local instance : NormedAddCommGroup PotentialField := inferInstance
private local instance : NormedSpace ℝ PotentialField := inferInstance
private local instance : NormedAddCommGroup C(K,NormalField) := inferInstance
private local instance : NormedSpace ℝ C(K,NormalField) := inferInstance
private local instance : NormedAddCommGroup C(K,PotentialField) := inferInstance
private local instance : NormedSpace ℝ C(K,PotentialField) := inferInstance

def potentialPathMap : C(K,NormalField) →L[ℝ] C(K,PotentialField) :=
  (normalPotentialMap.compLeftContinuousBounded Space).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem potentialPathMap_apply (N : C(K,NormalField)) (t : K) (x : Space) :
    potentialPathMap N t x = normalPotentialMap (N t x) := rfl

theorem potentialPathMap_norm : ‖potentialPathMap (K := K)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro N
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg N)).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg N)).mpr
  intro x
  change ‖normalPotentialMap (N t x)‖ ≤ ‖N‖
  exact (normalPotentialMap.le_of_opNorm_le normalPotentialMap_norm (N t x)).trans
    (by simpa only [one_mul] using ((N t).norm_coe_le_norm x).trans (N.norm_coe_le_norm t))

variable (m : SmoothCoefficientPath K Space) (c : ℝ) (hc : 0 < c)
  (hm : ∀ t x, c ≤ ‖m.field t x‖^2)

def potentialCoefficient : C(K,PotentialField) :=
  potentialPathMap (normalFunctional m c hc hm)

theorem potentialCoefficient_apply (t : K) (x : Space) :
    potentialCoefficient m c hc hm t x = potentialMultiplier (m.field t x) :=
  normalPotentialMap_eq (m.field t x) (normalFunctional m c hc hm t x)
    (normalFunctional_apply m c hc hm t x)

theorem potentialCoefficient_translated (a : Space) :
    translateCoefficientPath (potentialCoefficient m c hc hm) a =
      potentialPathMap (translateCoefficientPath (normalFunctional m c hc hm) a) := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  rfl

theorem potentialCoefficient_translation_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath (potentialCoefficient m c hc hm)) := by
  have he : translateCoefficientPath (potentialCoefficient m c hc hm) =
      fun a => potentialPathMap (translateCoefficientPath (normalFunctional m c hc hm) a) :=
    funext (potentialCoefficient_translated m c hc hm)
  rw [he]
  exact potentialPathMap.contDiff.comp (normalFunctional_translation_contDiff m c hc hm)

/-- The source coefficient passes through a linear contraction, with no radius or shift change. -/
theorem potentialCoefficient_translation_bound (Rc C Ri : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hRi : 2*gramCost c C 1*(Rc+1) ≤ Ri)
    (hbm : ∀ n t x, ‖iteratedFDeriv ℝ n (m.field t : Space → Space) x‖ ≤ C*majorant Rc 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (potentialCoefficient m c hc hm)) a‖ ≤
      (3*Ri*C)*majorant (4*Ri) 0 n := by
  have he : translateCoefficientPath (potentialCoefficient m c hc hm) =
      fun a => potentialPathMap (translateCoefficientPath (normalFunctional m c hc hm) a) :=
    funext (potentialCoefficient_translated m c hc hm)
  rw [he]
  have h := (potentialPathMap (K := K)).norm_iteratedFDeriv_comp_left
    ((normalFunctional_translation_contDiff m c hc hm).contDiffAt (x := a)) (n := n) ENat.LEInfty.out
  exact h.trans ((mul_le_mul_of_nonneg_right (potentialPathMap_norm (K := K)) (norm_nonneg _)).trans
    (by simpa only [one_mul] using normalFunctional_translation_bound m c hc hm Rc C Ri hRc hC hRi hbm n a))

end EulerSourcePotentialCoefficient
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual time coefficient of the vector potential, with uniform factorial bounds. -/

noncomputable section

namespace EulerSourcePotentialCoefficient

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerPacketCrossProduct EulerSourceNormalCoefficient EulerBoundedFieldCalculus
  EulerOperatorGevreyCalculus EulerGevrey EulerTimeLpGramGevrey EulerVolterraConvolution
open scoped BoundedContinuousFunction ContDiff

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup NormalField := inferInstance
private local instance : NormedSpace ℝ NormalField := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (ℝ →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (ℝ →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ ℝ →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ ℝ →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup C(K,NormalField) := inferInstance
private local instance : NormedSpace ℝ C(K,NormalField) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →ᵇ ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →ᵇ ℝ →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →ᵇ ℝ →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →ᵇ ℝ →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup PotentialField := inferInstance
private local instance : NormedSpace ℝ PotentialField := inferInstance
private local instance : NormedAddCommGroup C(K,PotentialField) := inferInstance
private local instance : NormedSpace ℝ C(K,PotentialField) := inferInstance

def timeNormalPath (N : C(K,NormalField)) (Q₁ : C(K,Space →ᵇ ℝ →L[ℝ] Space)) : C(K,NormalField) :=
  pathCompositionMap (pathCompositionMap N (pathAdjointMap N)) (pathAdjointMap Q₁) -
    (2 : ℝ) • pathCompositionMap (pathCompositionMap N Q₁) N

theorem timeNormalPath_apply (N : C(K,NormalField)) (Q₁ : C(K,Space →ᵇ ℝ →L[ℝ] Space))
    (t : K) (y : Space) : timeNormalPath N Q₁ t y = normalTimeMap (N t y) (Q₁ t y) := rfl

theorem timeNormalPath_translation (N : C(K,NormalField)) (Q₁ : C(K,Space →ᵇ ℝ →L[ℝ] Space))
    (a : Space) : translateCoefficientPath (timeNormalPath N Q₁) a =
      timeNormalPath (translateCoefficientPath N a) (translateCoefficientPath Q₁ a) := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro y
  rfl

section Families

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (N : X → C(K,NormalField)) (Q₁ : X → C(K,Space →ᵇ ℝ →L[ℝ] Space))
  (hN : ContDiff ℝ ∞ N) (hQ₁ : ContDiff ℝ ∞ Q₁)

include hN hQ₁ in
theorem timeNormalPath_contDiff : ContDiff ℝ ∞ (fun a => timeNormalPath (N a) (Q₁ a)) := by
  have hNa := (pathAdjointMap (α := Space) (K := K) (U := Space) (E := ℝ)).contDiff.comp hN
  have hQa := (pathAdjointMap (α := Space) (K := K) (U := ℝ) (E := Space)).contDiff.comp hQ₁
  have hNN := pathComposition_contDiff N (fun x => pathAdjointMap (N x)) hN hNa
  have hNQ := pathComposition_contDiff N Q₁ hN hQ₁
  have hA := pathComposition_contDiff
    (fun x => pathCompositionMap (N x) (pathAdjointMap (N x)))
    (fun x => pathAdjointMap (Q₁ x)) hNN hQa
  have hB := pathComposition_contDiff (fun x => pathCompositionMap (N x) (Q₁ x)) N hNQ hN
  exact hA.sub (hB.const_smul 2)

include hN hQ₁ in
theorem timeNormalPath_bound (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbN : ∀ n a, ‖iteratedFDeriv ℝ n N a‖ ≤ C*majorant R 0 n)
    (hbQ₁ : ∀ n a, ‖iteratedFDeriv ℝ n Q₁ a‖ ≤ D*majorant R 0 n)
    (n : ℕ) (a : X) :
    ‖iteratedFDeriv ℝ n (fun x => timeNormalPath (N x) (Q₁ x)) a‖ ≤
      (27*C^2*D)*majorant R 0 n := by
  let A := fun x => pathCompositionMap (pathCompositionMap (N x) (pathAdjointMap (N x)))
    (pathAdjointMap (Q₁ x))
  let B := fun x => pathCompositionMap (pathCompositionMap (N x) (Q₁ x)) (N x)
  have hNa := (pathAdjointMap (α := Space) (K := K) (U := Space) (E := ℝ)).contDiff.comp hN
  have hQa := (pathAdjointMap (α := Space) (K := K) (U := ℝ) (E := Space)).contDiff.comp hQ₁
  have hNN := pathComposition_contDiff N (fun x => pathAdjointMap (N x)) hN hNa
  have hNQ := pathComposition_contDiff N Q₁ hN hQ₁
  have hA : ContDiff ℝ ∞ A := pathComposition_contDiff _ _ hNN hQa
  have hB : ContDiff ℝ ∞ B := pathComposition_contDiff _ _ hNQ hN
  have hbNa := contraction_bound (pathAdjointMap (α := Space) (K := K) (U := Space) (E := ℝ))
    pathAdjointMap_norm N hN R C hR hC 0 hbN
  have hbQa := contraction_bound (pathAdjointMap (α := Space) (K := K) (U := ℝ) (E := Space))
    pathAdjointMap_norm Q₁ hQ₁ R D hR hD 0 hbQ₁
  have hbNN := pathComposition_bound N (fun x => pathAdjointMap (N x)) hN hNa
    R C C hR hC hC 0 0 hbN hbNa
  have hbNQ := pathComposition_bound N Q₁ hN hQ₁ R C D hR hC hD 0 0 hbN hbQ₁
  have hbA : ∀ j x, ‖iteratedFDeriv ℝ j A x‖ ≤ (3*(3*C*C)*D)*majorant R 0 j :=
    pathComposition_bound _ _ hNN hQa R (3*C*C) D hR (by positivity) hD 0 0 hbNN hbQa
  have hbB : ∀ j x, ‖iteratedFDeriv ℝ j B x‖ ≤ (3*(3*C*D)*C)*majorant R 0 j :=
    pathComposition_bound _ _ hNQ hN R (3*C*D) C hR (by positivity) hC 0 0 hbNQ hbN
  have hb₂B (j : ℕ) (x : X) :
      ‖iteratedFDeriv ℝ j (fun y => (2 : ℝ) • B y) x‖ ≤
        (2*(3*(3*C*D)*C))*majorant R 0 j := by
    rw [iteratedFDeriv_const_smul_apply' (hB.contDiffAt.of_le ENat.LEInfty.out), norm_smul]
    norm_num only [Real.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (hbB j x) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have h := sub_bound A (fun y => (2 : ℝ) • B y) hA (hB.const_smul 2)
    R (3*(3*C*C)*D) (2*(3*(3*C*D)*C)) 0 hbA hb₂B n a
  exact h.trans_eq (by ring)

end Families

variable (m m₁ : SmoothCoefficientPath K Space) (c : ℝ) (hc : 0 < c)
  (hm : ∀ t y, c ≤ ‖m.field t y‖^2)

def potentialTimeCoefficient : C(K,PotentialField) :=
  potentialPathMap (timeNormalPath (normalFunctional m c hc hm) (normalColumn m₁).field)

theorem potentialTimeCoefficient_apply (t : K) (y : Space) :
    potentialTimeCoefficient m m₁ c hc hm t y =
      potentialMultiplierDerivative (m.field t y) (m₁.field t y) := by
  have hn : m.field t y ≠ 0 := by
    intro hz
    have h := hm t y
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    linarith
  exact normalTimeMap_potential (m.field t y) (m₁.field t y)
    (normalFunctional m c hc hm t y) hn (normalFunctional_apply m c hc hm t y)

theorem potentialTimeCoefficient_translation :
    translateCoefficientPath (potentialTimeCoefficient m m₁ c hc hm) =
      fun a => potentialPathMap (timeNormalPath
        (translateCoefficientPath (normalFunctional m c hc hm) a)
        (translateCoefficientPath (normalColumn m₁).field a)) := by
  funext a
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro y
  rfl

theorem potentialTimeCoefficient_translation_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath (potentialTimeCoefficient m m₁ c hc hm)) := by
  rw [potentialTimeCoefficient_translation]
  have h := timeNormalPath_contDiff _ _
    (normalFunctional_translation_contDiff m c hc hm) (normalColumn m₁).translation_contDiff
  exact (potentialPathMap (K := K)).contDiff.comp h

/-- The derivative coefficient is polynomial in the already constructed normal functional. -/
theorem potentialTimeCoefficient_translation_bound (R C D : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbN : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath (normalFunctional m c hc hm)) a‖ ≤
      C*majorant R 0 n)
    (hbm₁ : ∀ n t y, ‖iteratedFDeriv ℝ n (m₁.field t : Space → Space) y‖ ≤ D*majorant R 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (potentialTimeCoefficient m m₁ c hc hm)) a‖ ≤
      (27*C^2*D)*majorant R 0 n := by
  have hQ (j : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ j (translateCoefficientPath (normalColumn m₁).field) x‖ ≤ D*majorant R 0 j := by
    apply (normalColumn m₁).norm_iteratedFDeriv_translation_le j (D*majorant R 0 j)
      (mul_nonneg hD (majorant_nonneg R hR 0 j))
    intro t y
    exact SmoothCoefficientPath.map_derivative_bound
      (ContinuousLinearMap.toSpanSingletonLIE ℝ Space).toLinearIsometry.toContinuousLinearMap
      (ContinuousLinearMap.toSpanSingletonLIE ℝ Space).toLinearIsometry.norm_toContinuousLinearMap_le
      m₁ j (D*majorant R 0 j) (hbm₁ j) t y
  rw [potentialTimeCoefficient_translation]
  exact contraction_bound (potentialPathMap (K := K)) potentialPathMap_norm _
    (timeNormalPath_contDiff _ _ (normalFunctional_translation_contDiff m c hc hm)
      (normalColumn m₁).translation_contDiff) R (27*C^2*D) hR (by positivity) 0
    (timeNormalPath_bound _ _ (normalFunctional_translation_contDiff m c hc hm)
      (normalColumn m₁).translation_contDiff R C D hR hC hD hbN hQ) n a

end EulerSourcePotentialCoefficient
end
end EulerChunkUnit

section EulerChunkUnit

/-! Same-radius mixed-word and continuous-time estimates for the actual angular operator. -/

noncomputable section

namespace EulerCylinderAnglePrimitive

open Set MeasureTheory EulerLiftedGradientSpace EulerParameterWordGevrey EulerGevrey
  EulerLpCylinderTranslation
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

theorem primitive_hasDerivWithinAt (s : Set ℝ) (t : ℝ) (u : ℝ → LiftL2 P)
    (ut : LiftL2 P) (hu : HasDerivWithinAt u ut s t) :
    HasDerivWithinAt (fun r => primitive P (u r)) (primitive P ut) s t :=
  (primitive P).hasFDerivAt.comp_hasDerivWithinAt t hu

theorem primitive_mixed_translation (a : LiftTangent) (u : LiftL2 P) :
    primitive P (translate P a u) = translate P a (primitive P u) :=
  primitive_translation P _ u

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

theorem primitive_block_bound (directions : ι → X) (q : ℕ)
    (f : X → LiftL2 P) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) :
    block directions q (fun y => primitive P (f y)) n x ≤ P*block directions q f n x :=
  (block_comp_clm_le directions q (primitive P) f hf n x).trans
    (mul_le_mul_of_nonneg_right (primitive_norm P) (block_nonneg directions q f n x))

theorem primitive_block_majorant (directions : ι → X) (q : ℕ)
    (f : X → LiftL2 P) (hf : ContDiff ℝ ∞ f) (R C : ℝ) (d : ℕ)
    (hb : ∀ n x, block directions q f n x ≤ C*majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y => primitive P (f y)) n x ≤ (P*C)*majorant R d n :=
  (primitive_block_bound P directions q f hf n x).trans
    ((mul_le_mul_of_nonneg_left (hb n x) (le_of_lt (Fact.out : 0 < P))).trans_eq
      (mul_assoc P C _).symm)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance
private local instance : NormedAddCommGroup (C(K,LiftL2 P) →L[ℝ] C(K,LiftL2 P)) := inferInstance
private local instance : NormedSpace ℝ (C(K,LiftL2 P) →L[ℝ] C(K,LiftL2 P)) := inferInstance

def pathPrimitive : C(K,LiftL2 P) →L[ℝ] C(K,LiftL2 P) :=
  (primitive P).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem pathPrimitive_apply (u : C(K,LiftL2 P)) (t : K) :
    pathPrimitive P u t = primitive P (u t) := rfl

theorem pathPrimitive_norm : ‖pathPrimitive (K := K) P‖ ≤ P := by
  have hP : 0 ≤ P := le_of_lt (Fact.out : 0 < P)
  apply ContinuousLinearMap.opNorm_le_bound _ hP
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg hP (norm_nonneg u))).mpr
  intro t
  exact ((primitive P).le_of_opNorm_le (primitive_norm P) (u t)).trans
    (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) hP)

/-- The angular operation preserves the same fixed base order and radius in the true time supremum. -/
theorem pathPrimitive_block_bound (directions : ι → X) (q : ℕ)
    (f : X → C(K,LiftL2 P)) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) :
    block directions q (fun y => pathPrimitive P (f y)) n x ≤ P*block directions q f n x := by
  have h := block_comp_clm_le (E := C(K,LiftL2 P)) (F := C(K,LiftL2 P))
    directions q (pathPrimitive (K := K) P) f hf n x
  have hn : ‖pathPrimitive (K := K) P‖ ≤ P := pathPrimitive_norm P
  exact h.trans (mul_le_mul_of_nonneg_right hn (block_nonneg directions q f n x))

theorem pathPrimitive_block_majorant (directions : ι → X) (q : ℕ)
    (f : X → C(K,LiftL2 P)) (hf : ContDiff ℝ ∞ f) (R C : ℝ) (d : ℕ)
    (hb : ∀ n x, block directions q f n x ≤ C*majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y => pathPrimitive P (f y)) n x ≤ (P*C)*majorant R d n :=
  (pathPrimitive_block_bound P directions q f hf n x).trans
    ((mul_le_mul_of_nonneg_left (hb n x) (le_of_lt (Fact.out : 0 < P))).trans_eq
      (mul_assoc P C _).symm)

end EulerCylinderAnglePrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-! Time differentiation of the actual normalized angular integral on the cylinder. -/

noncomputable section

namespace EulerCylinderAnglePrimitive

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerMetricTransport
  EulerVolterraConvolution
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
theorem pathPrimitive_translation (p : C(K,LiftL2 P)) (a : LiftTangent) :
    pathPrimitive P (pathTranslate P a p) = pathTranslate P a (pathPrimitive P p) := by
  apply ContinuousMap.ext
  intro t
  exact primitive_mixed_translation P a (p t)

theorem pathPrimitive_orbit_contDiff (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (pathPrimitive P p)) := by
  simpa only [Function.comp_def, pathPrimitive_translation] using
    (pathPrimitive (K := K) P).contDiff.comp hp

theorem primitive_sobolevPath (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) (q : ℕ) (t : K) :
    sobolevPath P q (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp) t =
      sobolevPrimitive P q (sobolevPath P q p hp t) := by
  apply value_injective P
  change value P (sobolevPath P q (pathPrimitive P p) _ t) =
    primitive P (value P (sobolevPath P q p hp t))
  rw [sobolevPath_value, sobolevPath_value]
  rfl

/-- The representative of the time-dependent L² primitive is the same explicit angular integral. -/
theorem pointField_primitive_formula (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (hmean : ∀ t y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y,(s : AddCircle P)))=0)
    (t : K) (y : Vector3) (θ : ℝ) :
    pointField P (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp) t (y,(θ : AddCircle P)) =
      EulerAngleMeanZeroPrimitive.primitive P
        (fun s => pointField P p hp t (y,(s : AddCircle P))) θ := by
  unfold pointField
  rw [primitive_sobolevPath P p hp 3 t]
  apply pointEvaluation_primitive_classical P (sobolevPath P 3 p hp t)
    (pointField P p hp t)
    (smoothField_continuous P _ (pointField_smooth P p hp t))
  · simpa only [sobolevPath_value] using pointField_ae P p hp t
  · exact hmean t

section Time

variable (T : ℝ) (hT : 0 ≤ T) (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hd in
theorem pathPrimitive_time_derivative (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (pathPrimitive P p)) (pathPrimitive P f t)
      (Icc (0 : ℝ) T) t :=
  primitive_hasDerivWithinAt P _ t (extendPath T hT p) (f t) (hd t)

include hd in
/-- The literal primitive differentiates within the closed time interval at every angle. -/
theorem classicalPrimitive_time_derivative
    (hpm : ∀ t y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y,(s : AddCircle P)))=0)
    (hfm : ∀ t y, (∫ s in (0 : ℝ)..P, pointField P f hf t (y,(s : AddCircle P)))=0)
    (t : Icc (0 : ℝ) T) (y : Vector3) (θ : ℝ) :
    HasDerivWithinAt (fun r => EulerAngleMeanZeroPrimitive.primitive P
        (fun s => pointField P p hp (projIcc 0 T hT r) (y,(s : AddCircle P))) θ)
      (EulerAngleMeanZeroPrimitive.primitive P
        (fun s => pointField P f hf t (y,(s : AddCircle P))) θ) (Icc (0 : ℝ) T) t := by
  have h := pointField_hasDerivWithinAt P T hT (pathPrimitive P p) (pathPrimitive P f)
    (pathPrimitive_orbit_contDiff P p hp) (pathPrimitive_orbit_contDiff P f hf)
    (pathPrimitive_time_derivative P T hT p f hd) t (y,(θ : AddCircle P))
  rw [pointField_primitive_formula P f hf hfm t y θ] at h
  apply h.congr_of_mem _ t.property
  intro r _
  exact (pointField_primitive_formula P p hp hpm (projIcc 0 T hT r) y θ).symm

end Time
end EulerCylinderAnglePrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The finite-dimensional algebra in the curl Piola identity.  Antisymmetrizing
`Fᵀ A F` transforms by the actual adjugate of `F`.  In particular, a
determinant-one change of variables transforms curl by `F⁻¹`.
-/

noncomputable section

namespace EulerPacketPiola

open EulerSmoothLimit EulerMeanBoundary Matrix InnerProductSpace

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def matrixAntisym (A : Mat3) : Fin 3 → ℝ :=
  ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

/-- The adjugate transformation law is a polynomial identity, without invertibility assumptions. -/
theorem matrixAntisym_congruence (F A : Mat3) :
    matrixAntisym (F.transpose * A * F) = F.adjugate.mulVec (matrixAntisym A) := by
  ext i
  fin_cases i <;>
    norm_num [matrixAntisym, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.adjugate_fin_three,
      Matrix.cons_val_two] <;>
    ring

def operatorMatrix (A : Space →L[ℝ] Space) : Mat3 :=
  fun i j => (A (EuclideanSpace.single j 1)) i

theorem operatorMatrix_apply (A : Space →L[ℝ] Space) (x : Space) (i : Fin 3) :
    (A x) i = (operatorMatrix A).mulVec (WithLp.ofLp x) i := by
  have hx : (∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ)) = x := by
    ext j
    simp [Pi.single_apply, mul_ite]
  calc
    (A x) i = (A (∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ))) i := by rw [hx]
    _ = (operatorMatrix A).mulVec (WithLp.ofLp x) i := by
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, operatorMatrix]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

theorem operatorMatrix_comp (A B : Space →L[ℝ] Space) :
    operatorMatrix (A.comp B) = operatorMatrix A * operatorMatrix B := by
  ext i j
  exact operatorMatrix_apply A (B (EuclideanSpace.single j 1)) i

theorem operatorMatrix_id : operatorMatrix (ContinuousLinearMap.id ℝ Space) = 1 := by
  ext i j
  simp [operatorMatrix, Matrix.one_apply]

theorem operatorMatrix_adjoint (A : Space →L[ℝ] Space) :
    operatorMatrix A.adjoint = (operatorMatrix A).transpose := by
  ext i j
  have hi := A.adjoint_inner_right (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simpa only [operatorMatrix, Matrix.transpose_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_one] using hi

theorem matrixAntisym_operator (A : Space →L[ℝ] Space) :
    matrixAntisym (operatorMatrix A) = WithLp.ofLp (curlMatrix A) := by
  ext i
  fin_cases i <;> rfl

theorem operatorMatrix_inverse (F : Space ≃L[ℝ] Space) :
    operatorMatrix F.toContinuousLinearMap * operatorMatrix F.symm.toContinuousLinearMap = 1 := by
  rw [← operatorMatrix_comp]
  have he : F.toContinuousLinearMap.comp F.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ Space := by ext x; simp
  rw [he, operatorMatrix_id]

theorem adjugate_operatorMatrix (F : Space ≃L[ℝ] Space)
    (hdet : (operatorMatrix F.toContinuousLinearMap).det = 1) :
    (operatorMatrix F.toContinuousLinearMap).adjugate =
      operatorMatrix F.symm.toContinuousLinearMap := by
  calc
    (operatorMatrix F.toContinuousLinearMap).adjugate =
        (operatorMatrix F.toContinuousLinearMap).adjugate *
          (operatorMatrix F.toContinuousLinearMap * operatorMatrix F.symm.toContinuousLinearMap) := by
      rw [operatorMatrix_inverse, Matrix.mul_one]
    _ = ((operatorMatrix F.toContinuousLinearMap).adjugate *
          operatorMatrix F.toContinuousLinearMap) * operatorMatrix F.symm.toContinuousLinearMap :=
      (Matrix.mul_assoc _ _ _).symm
    _ = operatorMatrix F.symm.toContinuousLinearMap := by
      rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]

/-- The actual Euclidean curl tensor transforms by the inverse under a unit Jacobian. -/
theorem curlMatrix_congruence (F : Space ≃L[ℝ] Space)
    (hdet : (operatorMatrix F.toContinuousLinearMap).det = 1)
    (A : Space →L[ℝ] Space) :
    curlMatrix (F.toContinuousLinearMap.adjoint.comp (A.comp F.toContinuousLinearMap)) =
      F.symm (curlMatrix A) := by
  have hm := matrixAntisym_congruence (operatorMatrix F.toContinuousLinearMap) (operatorMatrix A)
  rw [adjugate_operatorMatrix F hdet] at hm
  ext i
  change (curlMatrix (F.toContinuousLinearMap.adjoint.comp (A.comp F.toContinuousLinearMap))) i =
    (F.symm.toContinuousLinearMap (curlMatrix A)) i
  rw [operatorMatrix_apply F.symm.toContinuousLinearMap (curlMatrix A) i]
  have he := congrFun hm i
  rw [Matrix.mul_assoc, ← operatorMatrix_adjoint, ← operatorMatrix_comp, ← operatorMatrix_comp,
    matrixAntisym_operator, matrixAntisym_operator] at he
  exact he

/-- Algebraic Piola curl identity for a genuine first derivative in label coordinates. -/
theorem curlMatrix_piola (F : Space ≃L[ℝ] Space)
    (hdet : (operatorMatrix F.toContinuousLinearMap).det = 1)
    (B : Space →L[ℝ] Space) :
    curlMatrix (F.toContinuousLinearMap.adjoint.comp B) =
      F.symm (curlMatrix (B.comp F.symm.toContinuousLinearMap)) := by
  have h := curlMatrix_congruence F hdet (B.comp F.symm.toContinuousLinearMap)
  have he : (B.comp F.symm.toContinuousLinearMap).comp F.toContinuousLinearMap = B := by
    ext x
    simp
  rw [he] at h
  exact h

end EulerPacketPiola
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The actual curl Piola identity for a determinant-one coordinate map.
The derivative of the Jacobian cancels by symmetry of the genuine second
Fréchet derivative.  No curl identity or commutation relation is assumed.
-/

noncomputable section


namespace EulerPacketPiola

open EulerSmoothLimit EulerMeanBoundary EulerMeanCutoffCurl EulerVectorCalculus
  InnerProductSpace ContinuousLinearMap EulerTransverseGramInverse
open scoped ContDiff

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance

theorem adjoint_apply_coordinate (A : Space →L[ℝ] Space) (q : Space) (i : Fin 3) :
    (A.adjoint q) i = ⟪A (EuclideanSpace.single i 1), q⟫_ℝ := by
  simpa only [EuclideanSpace.inner_single_left, conj_trivial, one_mul] using
    A.adjoint_inner_right (EuclideanSpace.single i 1) q

/-- Pull back a Euclidean covector field by the actual derivative of the coordinate map. -/
def pullbackCovector (Ξ Q : Space → Space) (x : Space) : Space :=
  (fderiv ℝ Ξ x).adjoint (Q x)

/-- Symmetric second derivatives remove the entire derivative-of-Jacobian term from curl. -/
theorem curl_pullbackCovector (Ξ Q : Space → Space) (hΞ : ContDiff ℝ 2 Ξ)
    (x : Space) (hQ : DifferentiableAt ℝ Q x) :
    vectorCurl (pullbackCovector Ξ Q) x =
      curlMatrix ((fderiv ℝ Ξ x).adjoint.comp (fderiv ℝ Q x)) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ Ξ) x :=
    ((hΞ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  have hA : HasFDerivAt (fun y => (fderiv ℝ Ξ y).adjoint)
      ((realAdjoint (U := Space) (E := Space)).comp (fderiv ℝ (fderiv ℝ Ξ) x)) x :=
    (realAdjoint (U := Space) (E := Space)).hasFDerivAt.comp x hD.hasFDerivAt
  have hp := hA.clm_apply hQ.hasFDerivAt
  have hzero : curlMatrix
      (((realAdjoint (U := Space) (E := Space)).comp
        (fderiv ℝ (fderiv ℝ Ξ) x)).flip (Q x)) = 0 := by
    ext i
    change ((fderiv ℝ (fderiv ℝ Ξ) x (EuclideanSpace.single (i + 1) 1)).adjoint (Q x)) (i + 2) -
      ((fderiv ℝ (fderiv ℝ Ξ) x (EuclideanSpace.single (i + 2) 1)).adjoint (Q x)) (i + 1) = 0
    rw [adjoint_apply_coordinate, adjoint_apply_coordinate]
    have hs := ((hΞ.contDiffAt (x := x)).isSymmSndFDerivAt (n := 2) (by simp)).eq
      (EuclideanSpace.single (i + 1) 1) (EuclideanSpace.single (i + 2) 1)
    rw [hs, sub_self]
  change vectorCurl (fun y => (fderiv ℝ Ξ y).adjoint (Q y)) x = _
  rw [vectorCurl_eq_matrix _ x hp.differentiableAt, hp.fderiv, curlMatrix_add, hzero, add_zero]

/-- The source's slow transformed curl `d × Q`, with `d=F⁻ᵀ ∇`. -/
def transformedCurl (F : Space → Space ≃L[ℝ] Space) (Q : Space → Space) (x : Space) : Space :=
  curlMatrix ((fderiv ℝ Q x).comp (F x).symm.toContinuousLinearMap)

/-- For the actual Jacobian and unit determinant, `F⁻¹(d×Q)=curl(FᵀQ)`. -/
theorem piola_curl (Ξ Q : Space → Space) (hΞ : ContDiff ℝ 2 Ξ)
    (F : Space ≃L[ℝ] Space) (x : Space)
    (hF : fderiv ℝ Ξ x = F.toContinuousLinearMap)
    (hdet : (operatorMatrix F.toContinuousLinearMap).det = 1)
    (hQ : DifferentiableAt ℝ Q x) :
    F.symm (curlMatrix ((fderiv ℝ Q x).comp F.symm.toContinuousLinearMap)) =
      vectorCurl (pullbackCovector Ξ Q) x := by
  rw [curl_pullbackCovector Ξ Q hΞ x hQ, hF]
  exact (curlMatrix_piola F hdet (fderiv ℝ Q x)).symm

theorem pullbackCovector_smooth (Ξ Q : Space → Space)
    (hΞ : ContDiff ℝ ∞ Ξ) (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (pullbackCovector Ξ Q) :=
  ((realAdjoint (U := Space) (E := Space)).contDiff.comp
    (hΞ.fderiv_right (m := ∞) (by simp))).clm_apply hQ

/-- The transformed curl produces an actually divergence-free label velocity. -/
theorem divergence_piola_curl (Ξ Q : Space → Space)
    (hΞ : ContDiff ℝ ∞ Ξ) (hQ : ContDiff ℝ ∞ Q)
    (F : Space → Space ≃L[ℝ] Space)
    (hF : ∀ x, fderiv ℝ Ξ x = (F x).toContinuousLinearMap)
    (hdet : ∀ x, (operatorMatrix (F x).toContinuousLinearMap).det = 1) (x : Space) :
    divergence (fun y => (F y).symm (transformedCurl F Q y)) x = 0 := by
  have he : (fun y => (F y).symm (transformedCurl F Q y)) =
      vectorCurl (pullbackCovector Ξ Q) := by
    funext y
    exact piola_curl Ξ Q (hΞ.of_le ENat.LEInfty.out) (F y) y (hF y) (hdet y)
      ((hQ.differentiable (by simp)).differentiableAt)
  rw [he]
  exact divergence_curl (fun i y => pullbackCovector Ξ Q y i)
    ((contDiff_piLp 2).mp (pullbackCovector_smooth Ξ Q hΞ hQ)) x

end EulerPacketPiola
end
end EulerChunkUnit


