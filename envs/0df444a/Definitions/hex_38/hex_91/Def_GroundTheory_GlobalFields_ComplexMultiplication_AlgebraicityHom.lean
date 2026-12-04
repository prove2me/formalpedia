-- Prove2me | Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:47:47.86396+00:00
-- url     : https://prove2.me/theorems/38914736-fc4e-5de0-8e1c-a08c84f749c9
-- title:
--   Algebraicity Hom
-- statement:
--   Definitions and structural lemmas for Algebraicity Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityHom.lean

import Mathlib
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Definitions.hex_9c.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Endomorphisms
import Theorems.hex_06.hex_ce.Thm_GroundTheory_Arith_Abelian_Isogeny_homComp_toHom
import Theorems.hex_91.hex_b3.Thm_GroundTheory_Arith_Abelian_Isogeny_map_comp
import Theorems.hex_25.hex_b8.Thm_GroundTheory_Arith_Abelian_Isogeny_map_mulIsogeny
import Theorems.hex_74.hex_f0.Thm_GroundTheory_Arith_Abelian_Isogeny_map_ofMap
import Theorems.hex_55.hex_4c.Thm_GroundTheory_Arith_Abelian_Isogeny_toHom_ne_zero
import Theorems.hex_42.hex_64.Thm_GroundTheory_Arith_Abelian_adjoin_genX_genY
import Theorems.hex_06.hex_04.Thm_GroundTheory_Arith_Abelian_isogOfHom_toHom
import Theorems.hex_de.hex_06.Thm_GroundTheory_Arith_Abelian_isogOfHom_val
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_46.hex_15.Thm_GroundTheory_Global_ffMap_algebraMap
import Theorems.hex_9c.hex_36.Thm_GroundTheory_Global_ffMap_genX
import Theorems.hex_eb.hex_0c.Thm_GroundTheory_Global_ffMap_genY
import Theorems.hex_1a.hex_0b.Thm_GroundTheory_Global_isogBaseChange_val
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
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
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
open WeierstrassCurve GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point)
noncomputable section
namespace GroundTheory.Global
universe u
section FFMap
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
theorem ffMap_surjective (hσ : Function.Surjective σ) (E : WeierstrassCurve F) :
    Function.Surjective (ffMap σ E) := by
  let R : IntermediateField F' (E.map σ).toAffine.FunctionField :=
    { (ffMap σ E).fieldRange with
      algebraMap_mem' := fun c => by
        obtain ⟨a, rfl⟩ := hσ c
        exact ⟨algebraMap F _ a, ffMap_algebraMap σ E a⟩ }
  have hR : R = ⊤ := by
    rw [eq_top_iff, ← adjoin_genX_genY (W := E.map σ), IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact ⟨genX E, ffMap_genX σ E⟩
    · exact ⟨genY E, ffMap_genY σ E⟩
  intro z
  have hz : z ∈ R := hR ▸ IntermediateField.mem_top
  exact hz
end FFMap
section BcPt
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] (E E' : WeierstrassCurve F)
def bcPtMap : (E'.baseChange E.toAffine.FunctionField).toAffine.Point →+
    ((E'.baseChange F').baseChange (E.baseChange F').toAffine.FunctionField).toAffine.Point :=
  Point.map (W' := E') (bcEmb (F' := F') E)
end BcPt
section HomMap
variable {F F' : Type u} [Field F] [Field F'] [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F]
  [DecidableEq F'] (σ : F →+* F') {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  [E''.IsElliptic]
def homPtMap : (E'.baseChange E.toAffine.FunctionField).toAffine.Point →+
    ((E'.map σ).baseChange (E.map σ).toAffine.FunctionField).toAffine.Point :=
  letI := σ.toAlgebra
  bcPtMap (F' := F') E E'
omit [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F] [DecidableEq F'] in
theorem homPtMap_isogeny (φ : Isogeny E E') : homPtMap σ φ.1 = (φ.map σ).1 := by
  let _ := σ.toAlgebra
  let _ := Classical.decEq F'
  exact (isogBaseChange_val (F' := F') φ).symm
omit [IsAlgClosed F'] [DecidableEq F'] in
theorem homPtMap_mem (Q : isogHom E E') : homPtMap σ Q.1 ∈ isogHom (E.map σ) (E'.map σ) := by
  by_cases hQ : Q = 0
  · rw [hQ, ZeroMemClass.coe_zero, map_zero]
    exact zero_mem _
  · rw [← isogOfHom_val Q hQ, homPtMap_isogeny]
    exact ((isogOfHom Q hQ).map σ).toHom.2
def homMap : isogHom E E' →+ isogHom (E.map σ) (E'.map σ) where
  toFun Q := ⟨homPtMap σ Q.1, homPtMap_mem σ Q⟩
  map_zero' := Subtype.ext (map_zero (homPtMap σ))
  map_add' Q₁ Q₂ := Subtype.ext (map_add (homPtMap σ) Q₁.1 Q₂.1)
theorem homMap_toHom (φ : Isogeny E E') : homMap σ φ.toHom = (φ.map σ).toHom :=
  Subtype.ext rfl
theorem homMap_homComp (R : isogHom E' E'') (Q : isogHom E E') :
    homMap σ (homComp R Q) = homComp (homMap σ R) (homMap σ Q) := by
  by_cases hQ : Q = 0
  · simp only [hQ, homComp_zero_right, map_zero]
  by_cases hR : R = 0
  · simp only [hR, homComp_zero_left, map_zero]
  rw [← isogOfHom_toHom Q hQ, ← isogOfHom_toHom R hR, Isogeny.homComp_toHom, homMap_toHom,
    homMap_toHom, homMap_toHom, Isogeny.homComp_toHom, Isogeny.map_comp]
theorem homMap_one : homMap σ (1 : isogEnd E) = 1 := by
  rw [isogEnd_one_eq_mulIsogeny, homMap_toHom, Isogeny.map_mulIsogeny, ← isogEnd_one_eq_mulIsogeny]
def endMap : isogEnd E →+* isogEnd (E.map σ) where
  toFun := homMap σ
  map_one' := homMap_one σ
  map_mul' f g := homMap_homComp σ f g
  map_zero' := map_zero _
  map_add' := map_add _
theorem homMap_injective : Function.Injective (homMap σ : isogHom E E' → _) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  by_contra h
  rw [← isogOfHom_toHom Q h, homMap_toHom] at hQ
  exact Isogeny.toHom_ne_zero _ hQ
theorem homMap_surjective (hσ : Function.Surjective σ) :
    Function.Surjective (homMap σ : isogHom E E' → _) := by
  intro P
  by_cases hP : P = 0
  · exact ⟨0, by rw [hP, map_zero]⟩
  set ψ := isogOfHom P hP
  obtain ⟨x, hx⟩ := ffMap_surjective σ hσ E ψ.x
  obtain ⟨y, hy⟩ := ffMap_surjective σ hσ E ψ.y
  refine ⟨(Isogeny.ofMap σ ψ x y hx hy).toHom, ?_⟩
  rw [homMap_toHom, Isogeny.map_ofMap, isogOfHom_toHom]
def endMapEquiv (σ : F ≃+* F') : isogEnd E ≃+* isogEnd (E.map (σ : F →+* F')) :=
  RingEquiv.ofBijective (endMap (σ : F →+* F'))
    ⟨homMap_injective (σ : F →+* F'), homMap_surjective (σ : F →+* F') σ.surjective⟩
end HomMap
section ConstSet
open Elliptic
variable {F F' : Type u} [Field F] [Field F'] [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F]
  [DecidableEq F']
variable (E E' : WeierstrassCurve F) [E.IsElliptic] [E'.IsElliptic] in

def homConstSet : AddSubgroup F := (homConst E E').range
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
end ConstSet
section Lattice
open Elliptic
end Lattice
end GroundTheory.Global


