-- Prove2me | Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:41:38.667246+00:00
-- url     : https://prove2.me/theorems/1b4b45ba-0153-55c4-832f-12ef4736ba0d
-- title:
--   Differential Base Change
-- statement:
--   Definitions and structural lemmas for Differential Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean

import Mathlib
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Theorems.hex_2c.hex_85.Thm_GroundTheory_Arith_Abelian_liftPoint_genX
import Theorems.hex_34.hex_2c.Thm_GroundTheory_Arith_Abelian_liftPoint_genY
import Theorems.hex_f0.hex_2c.Thm_GroundTheory_Arith_Abelian_transcendental_genX
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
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
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply


set_option autoImplicit false
namespace GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']
section Emb
variable (E : WeierstrassCurve F) [E.IsElliptic]
omit [E.IsElliptic] in
theorem transcendental_genX_baseChange : Transcendental F (genX (E.baseChange F')) :=
  Transcendental.restrictScalars (algebraMap F F').injective (transcendental_genX _)
noncomputable def bcEmb :
    E.toAffine.FunctionField →ₐ[F] (E.baseChange F').toAffine.FunctionField :=
  liftPoint E (L := (E.baseChange F').toAffine.FunctionField) (u := genX (E.baseChange F'))
    (v := genY (E.baseChange F')) (equation_gen (E.baseChange F'))
    (transcendental_genX_baseChange E)
omit [E.IsElliptic] in
theorem bcEmb_genX : bcEmb (F' := F') E (genX E) = genX (E.baseChange F') :=
  liftPoint_genX _ _ _
omit [E.IsElliptic] in
theorem bcEmb_genY : bcEmb (F' := F') E (genY E) = genY (E.baseChange F') :=
  liftPoint_genY _ _ _
omit [E.IsElliptic] in

theorem transcendental_bcEmb {z : E.toAffine.FunctionField} (hz : Transcendental F z) :
    Transcendental F' (bcEmb (F' := F') E z) := by
  set K' := (E.baseChange F').toAffine.FunctionField
  set ι := bcEmb (F' := F') E
  intro halg
  have : FiniteDimensional F⟮z⟯ E.toAffine.FunctionField :=
    finiteDimensional_adjoin_of_transcendental E hz
  set A : IntermediateField F' K' := F'⟮ι z⟯
  have hA : Algebra.IsAlgebraic F' A := isAlgebraic_adjoin_simple halg.isIntegral
  have hmem : ∀ w ∈ F⟮z⟯, ι w ∈ A := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact mem_adjoin_simple_self F' _
    | algebraMap x =>
      rw [ι.commutes, IsScalarTower.algebraMap_apply F F' K']
      exact A.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let g : F⟮z⟯ →+* A :=
    { toFun := fun w => ⟨ι w, hmem w w.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hint : IsIntegral F⟮z⟯ (genX E) := Algebra.IsIntegral.isIntegral _
  set p := minpoly F⟮z⟯ (genX E)
  have hq : aeval (genX (E.baseChange F')) (p.map g) = 0 := by
    have e : (algebraMap A K').comp g = ι.toRingHom.comp (algebraMap F⟮z⟯ E.toAffine.FunctionField) := by
      ext w; rfl
    rw [aeval_def, eval₂_map, e, ← bcEmb_genX]
    have h2 := hom_eval₂ p (algebraMap F⟮z⟯ E.toAffine.FunctionField) ι.toRingHom (genX E)
    rw [← aeval_def, minpoly.aeval, map_zero] at h2
    exact h2.symm
  have hX : IsAlgebraic A (genX (E.baseChange F')) :=
    ⟨p.map g, (minpoly.monic hint).map g |>.ne_zero, hq⟩
  exact transcendental_genX (E.baseChange F') (hX.restrictScalars F')
end Emb
section Isog
variable [DecidableEq F'] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
noncomputable def bcPoint (φ : Isogeny E E') :
    ((E'.baseChange F').baseChange (E.baseChange F').toAffine.FunctionField).toAffine.Point :=
  Point.map (W' := E') (bcEmb (F' := F') E) φ.1
omit [DecidableEq F'] [E.IsElliptic] [E'.IsElliptic] in
theorem map_restrictScalars_eq {L : Type u} [Field L] [Algebra F' L] [DecidableEq L]
    (g : (E.baseChange F').toAffine.FunctionField →ₐ[F'] L)
    (X : (E'.baseChange (E.baseChange F').toAffine.FunctionField).toAffine.Point) :
    letI : Algebra F L := ((algebraMap F' L).comp (algebraMap F F')).toAlgebra
    haveI : IsScalarTower F F' L := IsScalarTower.of_algebraMap_eq' rfl
    Point.map (W' := E') (g.restrictScalars F) X =
      Point.map (W' := E'.baseChange F') g
        (X : ((E'.baseChange F').baseChange (E.baseChange F').toAffine.FunctionField).toAffine.Point) := by
  cases X <;> rfl
omit [DecidableEq F'] in
theorem isIsogeny_bcPoint (φ : Isogeny E E') :
    IsIsogeny (E.baseChange F') (E'.baseChange F') (bcPoint φ) := by
  rw [isIsogeny_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨x, y, h, he, hx⟩, -⟩ := φ.2
    show IsGenPt (E'.baseChange F') (Point.map (W' := E') (bcEmb (F' := F') E) φ.1)
    rw [he]
    exact transcendental_bcEmb E hx
  · rw [respectsAdd_iff]
    intro L _ _ _ P₁ P₂ h₁ h₂ h₃
    let _ : Algebra F L := ((algebraMap F' L).comp (algebraMap F F')).toAlgebra
    have _ : IsScalarTower F F' L := IsScalarTower.of_algebraMap_eq' rfl
    have res : ∀ P : ((E.baseChange F').baseChange L).toAffine.Point,
        IsGenPt (E.baseChange F') P → IsGenPt E (P : (E.baseChange L).toAffine.Point) := by
      intro P hP
      cases P with
      | zero => exact hP.elim
      | some x y h => exact Transcendental.restrictScalars (algebraMap F F').injective hP
    have key : ∀ (P : ((E.baseChange F').baseChange L).toAffine.Point)
        (hP : IsGenPt (E.baseChange F') P),
        Point.map (genEval (E.baseChange F') P hP) (bcPoint φ) =
          φ.app (P : (E.baseChange L).toAffine.Point) (res P hP) := by
      intro P hP
      have hg : ((genEval (E.baseChange F') P hP).restrictScalars F).comp (bcEmb (F' := F') E) =
          genEval E (P : (E.baseChange L).toAffine.Point) (res P hP) := by
        refine eq_genEval E _ ?_ _
        cases P with
        | zero => exact hP.elim
        | some u v hv =>
          simp only [GroundTheory.Arith.Abelian.genericPoint, Point.map_some]
          congr 1
          · show genEval (E.baseChange F') _ hP (bcEmb (F' := F') E (genX E)) = u
            rw [bcEmb_genX]; exact genEval_genX (E.baseChange F') _ hP
          · show genEval (E.baseChange F') _ hP (bcEmb (F' := F') E (genY E)) = v
            rw [bcEmb_genY]; exact genEval_genY (E.baseChange F') _ hP
      unfold Isogeny.app
      rw [← hg, ← Point.map_map, map_restrictScalars_eq]
      rfl
    rw [key _ h₃, key _ h₁, key _ h₂]
    exact φ.app_add (res _ h₁) (res _ h₂) (res _ h₃)
noncomputable def isogBaseChange (φ : Isogeny E E') : Isogeny (E.baseChange F') (E'.baseChange F') :=
  ⟨bcPoint φ, isIsogeny_bcPoint φ⟩
end Isog
section Diff
variable (E : WeierstrassCurve F) [E.IsElliptic]
noncomputable def bcDiff :
    Ω[E.toAffine.FunctionField⁄F] →+ Ω[(E.baseChange F').toAffine.FunctionField⁄F'] :=
  letI : Algebra E.toAffine.FunctionField (E.baseChange F').toAffine.FunctionField :=
    (bcEmb (F' := F') E).toRingHom.toAlgebra
  haveI : IsScalarTower F E.toAffine.FunctionField (E.baseChange F').toAffine.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun a => ((bcEmb (F' := F') E).commutes a).symm
  (KaehlerDifferential.map F F' E.toAffine.FunctionField
    (E.baseChange F').toAffine.FunctionField).toAddMonoidHom
variable [DecidableEq F'] {E} {E' : WeierstrassCurve F}
variable [E'.IsElliptic]
end Diff
end GroundTheory.Global


