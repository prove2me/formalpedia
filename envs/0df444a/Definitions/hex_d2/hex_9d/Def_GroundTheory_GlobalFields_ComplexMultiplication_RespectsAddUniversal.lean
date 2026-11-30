-- Prove2me | Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:34:28.10538+00:00
-- url     : https://prove2.me/theorems/d29d869a-39cd-57a9-9072-13f4617dc734
-- title:
--   Respects Add Universal
-- statement:
--   Definitions and structural lemmas for Respects Add Universal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/RespectsAddUniversal.lean

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
import Theorems.hex_86.hex_13.Thm_GroundTheory_Arith_Abelian_pointCongr_some
import Theorems.hex_f0.hex_2c.Thm_GroundTheory_Arith_Abelian_transcendental_genX
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom


set_option autoImplicit false
namespace GroundTheory.Global
noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian IntermediateField
universe u
variable {F : Type u} [Field F]
section AlgPts
variable (E : WeierstrassCurve F) (L : Type*) {M : Type*} [Field L] [Algebra F L] [Field M]
  [Algebra F M] [Algebra L M] [IsScalarTower F L M] [DecidableEq M]
def TransOver : (E.baseChange M).toAffine.Point → Prop
  | .zero => False
  | .some x _ _ => Transcendental L x
def algPts : AddSubgroup (E.baseChange M).toAffine.Point :=
  (Point.map (W' := E) ((algebraicClosure L M).val.restrictScalars F)).range
omit [DecidableEq M] in

theorem isIntegral_y {x y : M} (h : (E.baseChange M).toAffine.Equation x y)
    (hx : x ∈ algebraicClosure L M) : y ∈ algebraicClosure L M := by
  set S := algebraicClosure L M
  have e := (equation_iff _ _).mp h
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at e
  have hc : ∀ c : F, algebraMap F M c ∈ S := fun c => by
    rw [IsScalarTower.algebraMap_apply F L M]; exact S.algebraMap_mem _
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : S, (c₁ : M) = algebraMap F M E.a₁ * x + algebraMap F M E.a₃ :=
    ⟨⟨_, S.add_mem (S.mul_mem (hc _) hx) (hc _)⟩, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : S, (c₀ : M) = x ^ 3 + algebraMap F M E.a₂ * x ^ 2 +
      algebraMap F M E.a₄ * x + algebraMap F M E.a₆ :=
    ⟨⟨_, S.add_mem (S.add_mem (S.add_mem (pow_mem hx 3)
      (S.mul_mem (hc _) (pow_mem hx 2))) (S.mul_mem (hc _) hx)) (hc _)⟩, rfl⟩
  have hy : IsIntegral S y := by
    refine ⟨X ^ 2 + C c₁ * X - C c₀, ?_, ?_⟩
    · have : (X ^ 2 + C c₁ * X - C c₀ : S[X]) = X ^ 2 + (C c₁ * X - C c₀) := by ring
      rw [this]
      exact monic_X_pow_add (by compute_degree!)
    · have key : y ^ 2 + (algebraMap F M E.a₁ * x + algebraMap F M E.a₃) * y -
          (x ^ 3 + algebraMap F M E.a₂ * x ^ 2 + algebraMap F M E.a₄ * x + algebraMap F M E.a₆) =
            0 := by linear_combination e
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
        IntermediateField.algebraMap_apply, hc₁, hc₀]
      exact key
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans (R := L) (A := S) y hy)
theorem mem_algPts_iff_of_ne_zero {x y : M} (h : (E.baseChange M).toAffine.Nonsingular x y) :
    (Point.some x y h) ∈ algPts E L ↔ IsAlgebraic L x := by
  constructor
  · rintro ⟨P, hP⟩
    cases P with
    | zero => exact absurd hP (Point.some_ne_zero h).symm
    | some u v h' =>
      rw [Point.map_some, Point.some.injEq] at hP
      rw [← hP.1]
      exact mem_algebraicClosure_iff.1 u.2
  · intro hx
    have hx' := mem_algebraicClosure_iff.2 hx
    have hy := isIntegral_y E L h.1 hx'
    have h' : (E.baseChange (algebraicClosure L M)).toAffine.Nonsingular ⟨x, hx'⟩ ⟨y, hy⟩ :=
      (E.toAffine.baseChange_nonsingular (f := (algebraicClosure L M).val.restrictScalars F)
        (algebraicClosure L M).val.injective _ _).mp h
    exact ⟨.some _ _ h', by rw [Point.map_some]; rfl⟩
end AlgPts
section Trans
variable (E : WeierstrassCurve F) {L M : Type*} [Field L] [Algebra F L] [Field M]
  [Algebra F M] [Algebra L M] [IsScalarTower F L M] [DecidableEq L] [DecidableEq M]
variable {E} in
theorem TransOver.isGenPt {P : (E.baseChange M).toAffine.Point} (h : TransOver E L P) :
    IsGenPt E P := by
  cases P with
  | zero => exact h.elim
  | some x y _ => exact Transcendental.of_tower_top F h
theorem transOver_of_notMem {P : (E.baseChange M).toAffine.Point} (h : P ∉ algPts E L) :
    TransOver E L P := by
  cases P with
  | zero => exact h (zero_mem _)
  | some x y hxy => exact fun hx => h ((mem_algPts_iff_of_ne_zero E L hxy).2 hx)
theorem notMem_of_transOver {P : (E.baseChange M).toAffine.Point} (h : TransOver E L P) :
    P ∉ algPts E L := by
  cases P with
  | zero => exact h.elim
  | some x y hxy => exact fun hm => h ((mem_algPts_iff_of_ne_zero E L hxy).1 hm)
theorem map_mem_algPts (A : (E.baseChange L).toAffine.Point) :
    Point.map (IsScalarTower.toAlgHom F L M) A ∈ algPts E L := by
  refine ⟨Point.map ((IsScalarTower.toAlgHom L L (algebraicClosure L M)).restrictScalars F) A, ?_⟩
  rw [Point.map_map]
  congr 1
variable {E} in
theorem TransOver.add_left {B : (E.baseChange M).toAffine.Point} (hB : TransOver E L B)
    (A : (E.baseChange L).toAffine.Point) :
    TransOver E L (Point.map (IsScalarTower.toAlgHom F L M) A + B) := by
  refine transOver_of_notMem E fun hm => notMem_of_transOver E hB ?_
  have := sub_mem hm (map_mem_algPts E A)
  rwa [add_sub_cancel_left] at this
end Trans
section BaseChange
omit [Field F] in
theorem baseChange_baseChange {F : Type*} [CommRing F] (E : WeierstrassCurve F) (A B : Type*)
    [CommRing A] [CommRing B] [Algebra F A] [Algebra F B] [Algebra A B] [IsScalarTower F A B] :
    (E.baseChange A).baseChange B = E.baseChange B := by
  show E.map ((algebraMap A B).comp (algebraMap F A)) = E.map (algebraMap F B)
  rw [← IsScalarTower.algebraMap_eq]
end BaseChange
section Universal
variable (E : WeierstrassCurve F) [E.IsElliptic]
abbrev univField : Type u := (E.baseChange E.toAffine.FunctionField).toAffine.FunctionField
def univPt₁ : (E.baseChange (univField E)).toAffine.Point :=
  Point.map (IsScalarTower.toAlgHom F E.toAffine.FunctionField (univField E)) (genericPoint E)
def univPt₂ : (E.baseChange (univField E)).toAffine.Point :=
  pointCongr (baseChange_baseChange E _ _) (genericPoint (E.baseChange E.toAffine.FunctionField))
theorem isGenPt_univPt₁ : IsGenPt E (univPt₁ E) :=
  isGenPt_map E _ (transcendental_genX E)
theorem transOver_univPt₂ : TransOver E E.toAffine.FunctionField (univPt₂ E) := by
  rw [univPt₂, GroundTheory.Arith.Abelian.genericPoint, pointCongr_some]
  exact transcendental_genX _
theorem isGenPt_univPt₂ : IsGenPt E (univPt₂ E) := (transOver_univPt₂ E).isGenPt
theorem isGenPt_univPt₁₂ : IsGenPt E (univPt₁ E + univPt₂ E) := by
  have := (transOver_univPt₂ E).add_left (genericPoint E)
  exact this.isGenPt
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic]
  (Q : (E'.baseChange E.toAffine.FunctionField).toAffine.Point)
def UnivAdd : Prop :=
  Point.map (genEval E (univPt₁ E + univPt₂ E) (isGenPt_univPt₁₂ E)) Q =
    Point.map (genEval E (univPt₁ E) (isGenPt_univPt₁ E)) Q +
      Point.map (genEval E (univPt₂ E) (isGenPt_univPt₂ E)) Q
end Universal
section Criterion
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  (Q : (E'.baseChange E.toAffine.FunctionField).toAffine.Point)
end Criterion
end
end GroundTheory.Global


