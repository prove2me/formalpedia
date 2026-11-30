-- Prove2me | Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:58:33.437433+00:00
-- url     : https://prove2.me/theorems/6ecb3811-52de-47dc-a1bf-2141bbdf5fdb
-- title:
--   Isogeny Separable
-- statement:
--   Definitions and structural lemmas for Isogeny Separable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenySeparable.lean

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Theorems.hex_fd.hex_6b.Thm_GroundTheory_Arith_Abelian_Isogeny_app_add_constMap
import Theorems.hex_0c.hex_36.Thm_GroundTheory_Arith_Abelian_map_translate_genericPoint
import Theorems.hex_f5.hex_3b.Thm_GroundTheory_Arith_Abelian_translate_translate
import Theorems.hex_d9.hex_55.Thm_GroundTheory_Arith_Abelian_translate_translate_neg
import Theorems.hex_5c.hex_b5.Thm_GroundTheory_Arith_Abelian_translate_zero
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_a6.hex_14.Thm_P2M_GroundTheory_Arith_Abelian_algHom_eq_of_map_genericPoint__d74ac6c6f0e7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some


set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic]
namespace Isogeny
theorem exists_ker_of_algHom (φ : Isogeny E E')
    (σ : E.toAffine.FunctionField →ₐ[φ.comap.fieldRange]
      AlgebraicClosure E.toAffine.FunctionField) :
    ∃ T : E.toAffine.Point, T ∈ φ.pointHom.ker ∧ σ.restrictScalars F =
      (IsScalarTower.toAlgHom F E.toAffine.FunctionField
        (AlgebraicClosure E.toAffine.FunctionField)).comp (translate E T) := by
  classical
  set K := E.toAffine.FunctionField
  set Ω := AlgebraicClosure K
  set ι := IsScalarTower.toAlgHom F K Ω
  set σF := σ.restrictScalars F
  have hσφ : σF.comp φ.comap = ι.comp φ.comap := by
    refine AlgHom.ext fun f => ?_
    have := σ.commutes ⟨φ.comap f, f, rfl⟩
    simp only [AlgHom.comp_apply]
    exact this
  set G := genericPoint E
  have hσg : IsGenPt E (Point.map σF G) := isGenPt_map_genericPoint E σF
  have hιg : IsGenPt E (Point.map ι G) := isGenPt_map_genericPoint E ι
  have happ : φ.app _ hσg = φ.app _ hιg := by
    rw [φ.app_eq_map_comp, φ.app_eq_map_comp, ← eq_genEval E σF rfl hσg,
      ← eq_genEval E ι rfl hιg, hσφ]
  set Z := Point.map σF G - Point.map ι G with hZ
  have hsum : Point.map ι G + Z = Point.map σF G := by rw [hZ]; abel
  by_cases hZg : IsGenPt E Z
  · exfalso
    have e := φ.app_add hιg hZg (hsum ▸ hσg)
    rw [φ.app_congr hsum _ hσg, happ, left_eq_add] at e
    exact isGenPt_ne_zero E' (φ.isGenPt_app Z hZg) e
  · obtain ⟨T, hT⟩ := exists_map_eq_of_not_isGenPt E Z hZg
    rw [← hT] at hsum
    have key := φ.app_add_constMap hιg T (hsum ▸ hσg)
    rw [φ.app_congr hsum _ hσg, happ, left_eq_add] at key
    have hker : φ.pointMap T = 0 :=
      constMap_injective E' Ω (by rw [key, map_zero])
    refine ⟨T, hker, ?_⟩
    apply algHom_eq_of_map_genericPoint' E
    rw [← hsum, ← Point.map_map, map_translate_genericPoint, map_add]
    exact congrArg _ (map_constMap E ι T).symm
theorem finSepDegree_le_card_ker (φ : Isogeny E E') :
    Field.finSepDegree φ.comap.fieldRange E.toAffine.FunctionField ≤ Nat.card φ.pointHom.ker := by
  classical
  let f : Field.Emb φ.comap.fieldRange E.toAffine.FunctionField → φ.pointHom.ker := fun σ =>
    ⟨(φ.exists_ker_of_algHom σ).choose, (φ.exists_ker_of_algHom σ).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro σ τ h
    have e1 := (φ.exists_ker_of_algHom σ).choose_spec.2
    have e2 := (φ.exists_ker_of_algHom τ).choose_spec.2
    have hT : (φ.exists_ker_of_algHom σ).choose = (φ.exists_ker_of_algHom τ).choose :=
      congrArg Subtype.val h
    apply AlgHom.restrictScalars_injective F
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [hT]
  exact Nat.card_le_card_of_injective f hf
noncomputable def kerAut (φ : Isogeny E E') (T : φ.pointHom.ker) :
    E.toAffine.FunctionField ≃ₐ[φ.comap.fieldRange] E.toAffine.FunctionField :=
  AlgEquiv.ofAlgHom (φ.kerTranslate T) (φ.kerTranslate (-T))
    (AlgHom.ext fun f => translate_translate_neg E T f)
    (AlgHom.ext fun f => by
      have := translate_translate_neg E (-(T : E.toAffine.Point)) f
      rw [neg_neg] at this
      exact this)
theorem kerAut_apply (φ : Isogeny E E') (T : φ.pointHom.ker) (f : E.toAffine.FunctionField) :
    φ.kerAut T f = translate E T f := rfl
noncomputable def kerAutHom (φ : Isogeny E E') :
    Multiplicative φ.pointHom.ker →*
      (E.toAffine.FunctionField ≃ₐ[φ.comap.fieldRange] E.toAffine.FunctionField) where
  toFun T := φ.kerAut T.toAdd
  map_one' := AlgEquiv.ext fun f => by
    rw [kerAut_apply]
    exact DFunLike.congr_fun (translate_zero E) f
  map_mul' S T := AlgEquiv.ext fun f => by
    rw [AlgEquiv.mul_apply, kerAut_apply, kerAut_apply, kerAut_apply, toAdd_mul,
      AddSubgroup.coe_add, translate_translate]
theorem kerAutHom_injective (φ : Isogeny E E') : Function.Injective φ.kerAutHom := by
  intro S T h
  have := φ.kerTranslate_injective (a₁ := S.toAdd) (a₂ := T.toAdd)
    (AlgHom.ext fun f => DFunLike.congr_fun h f)
  exact this
noncomputable def fixedKer (φ : Isogeny E E') :
    IntermediateField φ.comap.fieldRange E.toAffine.FunctionField :=
  fixedField φ.kerAutHom.range
theorem card_kerAutHom_range (φ : Isogeny E E') :
    Nat.card φ.kerAutHom.range = Nat.card φ.pointHom.ker := by
  rw [← Nat.card_congr (MonoidHom.ofInjective φ.kerAutHom_injective).toEquiv]
  rfl
theorem card_ker_le_finSepDegree_fixedKer (φ : Isogeny E E') :
    Nat.card φ.pointHom.ker ≤ Field.finSepDegree φ.fixedKer E.toAffine.FunctionField := by
  have := φ.finiteDimensional
  rw [← card_kerAutHom_range]
  let ι := IsScalarTower.toAlgHom φ.fixedKer E.toAffine.FunctionField
    (AlgebraicClosure E.toAffine.FunctionField)
  let f : φ.kerAutHom.range → Field.Emb φ.fixedKer E.toAffine.FunctionField := fun h =>
    ι.comp { (h.1 : E.toAffine.FunctionField ≃ₐ[φ.comap.fieldRange] _).toRingHom with
      commutes' := fun x => (mem_fixedField_iff _ _).mp x.2 h.1 h.2 }
  have hf : Function.Injective f := by
    intro h₁ h₂ e
    refine Subtype.ext (AlgEquiv.ext fun x => ι.toRingHom.injective ?_)
    exact DFunLike.congr_fun e x
  exact Nat.card_le_card_of_injective f hf
theorem finSepDegree_fixedKer (φ : Isogeny E E') :
    Field.finSepDegree φ.comap.fieldRange φ.fixedKer = 1 := by
  have := φ.finiteDimensional
  have hmul := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic φ.comap.fieldRange φ.fixedKer
    E.toAffine.FunctionField
  have h1 := φ.finSepDegree_le_card_ker
  have h2 := φ.card_ker_le_finSepDegree_fixedKer
  have h3 : 0 < Field.finSepDegree φ.fixedKer E.toAffine.FunctionField :=
    Nat.pos_of_ne_zero (NeZero.ne _)
  have h4 : 0 < Field.finSepDegree φ.comap.fieldRange φ.fixedKer := Nat.pos_of_ne_zero (NeZero.ne _)
  have : Field.finSepDegree φ.comap.fieldRange φ.fixedKer *
      Field.finSepDegree φ.fixedKer E.toAffine.FunctionField ≤
      1 * Field.finSepDegree φ.fixedKer E.toAffine.FunctionField := by
    rw [hmul, one_mul]; exact h1.trans h2
  have := Nat.le_of_mul_le_mul_right this h3
  omega
instance isPurelyInseparable_fixedKer (φ : Isogeny E E') :
    IsPurelyInseparable φ.comap.fieldRange φ.fixedKer :=
  isPurelyInseparable_of_finSepDegree_eq_one φ.finSepDegree_fixedKer
noncomputable def insepDeg (φ : Isogeny E E') : ℕ :=
  Module.finrank φ.comap.fieldRange φ.fixedKer
end Isogeny
end GroundTheory.Arith.Abelian


