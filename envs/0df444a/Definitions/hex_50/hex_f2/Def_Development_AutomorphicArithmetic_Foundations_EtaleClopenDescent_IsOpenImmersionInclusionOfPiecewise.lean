-- Prove2me | Definitions.hex_50.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsOpenImmersionInclusionOfPiecewise
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsOpenImmersionInclusionOfPiecewise
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:23:12.675135+00:00
-- url     : https://prove2.me/theorems/50f2695b-f241-5d4a-b8f6-def9f245257e
-- title:
--   Is Open Immersion Inclusion Of Piecewise
-- statement:
--   Definitions and structural lemmas for Is Open Immersion Inclusion Of Piecewise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsOpenImmersionInclusionOfPiecewise.lean

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Definitions.hex_92.hex_6c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitOfCofilteredAffineBaseChangeSquares
import Definitions.hex_28.hex_f5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
import Theorems.hex_87.hex_09.Thm_LateralTheory_E_LeafInclPiecePf_bcLift_lvl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf LateralTheory.E.LeafInclPiecePf
namespace UpperTheory.Cb.StagedBaseChange
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
abbrev Idx (R1 : Subalgebra k Ω) : Type := {S : Subalgebra k Ω // R1 ≤ S ∧ S.FG}
def ringF (R1 : Subalgebra k Ω) : Idx R1 ⥤ CommRingCat.{0} where
  obj S := CommRingCat.of S.1
  map f := CommRingCat.ofHom (Subalgebra.inclusion (leOfHom f)).toRingHom
def ringC (R1 : Subalgebra k Ω) : Cocone (ringF R1) where
  pt := CommRingCat.of Ω
  ι := { app := fun S => CommRingCat.ofHom (algebraMap S.1 Ω) }
def baseD (R1 : Subalgebra k Ω) : (Idx R1)ᵒᵖ ⥤ Scheme.{0} := (ringF R1).op ⋙ Scheme.Spec
def baseC (R1 : Subalgebra k Ω) : Cone (baseD R1) := Scheme.Spec.mapCone (ringC R1).op
instance (R1 : Subalgebra k Ω) {i j : (Idx R1)ᵒᵖ} (f : i ⟶ j) : IsAffineHom ((baseD R1).map f) := by
  show IsAffineHom (Spec.map _)
  infer_instance
theorem lvl_fst {A B D0 : Subalgebra k Ω} (hA : D0 ≤ A) (hB : D0 ≤ B) (hAB : A ≤ B)
    {D : Scheme.{0}} (q : D ⟶ Sp D0) :
    lvl hA hB hAB q ≫ pullback.fst q (incl hA) = pullback.fst q (incl hB) :=
  pullback.lift_fst _ _ _
theorem lvl_snd {A B D0 : Subalgebra k Ω} (hA : D0 ≤ A) (hB : D0 ≤ B) (hAB : A ≤ B)
    {D : Scheme.{0}} (q : D ⟶ Sp D0) :
    lvl hA hB hAB q ≫ pullback.snd q (incl hA) = pullback.snd q (incl hB) ≫ incl hAB :=
  pullback.lift_snd _ _ _
theorem lvl_comp {A B C D0 : Subalgebra k Ω} (hA : D0 ≤ A) (hB : D0 ≤ B) (hC : D0 ≤ C) (hAB : A ≤ B) (hBC : B ≤ C)
    {D : Scheme.{0}} (q : D ⟶ Sp D0) :
    lvl hB hC hBC q ≫ lvl hA hB hAB q = lvl hA hC (hAB.trans hBC) q := by
  apply pullback.hom_ext
  · rw [Category.assoc, lvl_fst, lvl_fst, lvl_fst]
  · rw [Category.assoc, lvl_snd, reassoc_of% (lvl_snd hB hC hBC q), lvl_snd, incl_comp hAB (hAB.trans hBC) hBC]
theorem lvl_self {A D0 : Subalgebra k Ω} (hA : D0 ≤ A) {D : Scheme.{0}} (q : D ⟶ Sp D0) :
    lvl hA hA le_rfl q = 𝟙 _ := by
  have h : incl (le_refl A) = 𝟙 (Sp A) := by
    rw [incl, show CommRingCat.ofHom (Subalgebra.inclusion (le_refl A)).toRingHom = 𝟙 _ from by ext; rfl]
    exact Scheme.Spec.map_id _
  apply pullback.hom_ext
  · rw [lvl_fst, Category.id_comp]
  · rw [lvl_snd, h, Category.comp_id, Category.id_comp]
def stageD {R R1 : Subalgebra k Ω} (h1 : R ≤ R1) {D : Scheme.{0}} (q : D ⟶ Sp R) : (Idx R1)ᵒᵖ ⥤ Scheme.{0} where
  obj S := pullback q (incl (h1.trans S.unop.2.1))
  map {S T} f := lvl (h1.trans T.unop.2.1) (h1.trans S.unop.2.1) (leOfHom f.unop) q
  map_id S := lvl_self _ q
  map_comp {S T V} f g := (lvl_comp _ _ _ (leOfHom g.unop) (leOfHom f.unop) q).symm
def stageP {R R1 : Subalgebra k Ω} (h1 : R ≤ R1) {D : Scheme.{0}} (q : D ⟶ Sp R) : stageD h1 q ⟶ baseD R1 where
  app S := pullback.snd q (incl (h1.trans S.unop.2.1))
  naturality {S T} f := lvl_snd (h1.trans T.unop.2.1) (h1.trans S.unop.2.1) (leOfHom f.unop) q
def stageC {R R1 : Subalgebra k Ω} (h1 : R ≤ R1) {Y D : Scheme.{0}} {g : Y ⟶ Sp Ω} {q : D ⟶ Sp R} {v : Y ⟶ D}
    (w : v ≫ q = g ≫ toR R) : Cone (stageD h1 q) where
  pt := Y
  π := { app := fun S => bcLift (h1.trans S.unop.2.1) w
         naturality := fun S T f => (Category.id_comp _).trans
          (bcLift_lvl (h1.trans T.unop.2.1) (h1.trans S.unop.2.1) (leOfHom f.unop) w).symm }
section
variable {R R1 : Subalgebra k Ω} (h1 : R ≤ R1) {DU DW : Scheme.{0}} (qU : DU ⟶ Sp R) (qW : DW ⟶ Sp R)
  (ψ : pullback qW (incl h1) ⟶ pullback qU (incl h1))
  (hψ : ψ ≫ pullback.snd qU (incl h1) = pullback.snd qW (incl h1))
include h1 in
theorem descMap_fst {A : Subalgebra k Ω} (hA : R ≤ A) (h1A : R1 ≤ A) :
    descMap h1 hA h1A qU qW ψ hψ ≫ pullback.fst qU (incl hA) =
      lvl h1 hA h1A qW ≫ ψ ≫ pullback.fst qU (incl h1) :=
  pullback.lift_fst _ _ _
theorem descMap_snd {A : Subalgebra k Ω} (hA : R ≤ A) (h1A : R1 ≤ A) :
    descMap h1 hA h1A qU qW ψ hψ ≫ pullback.snd qU (incl hA) = pullback.snd qW (incl hA) :=
  pullback.lift_snd _ _ _
theorem descMap_lvl {A B : Subalgebra k Ω} (hA : R ≤ A) (hB : R ≤ B) (h1A : R1 ≤ A) (h1B : R1 ≤ B) (hAB : A ≤ B) :
    lvl hA hB hAB qW ≫ descMap h1 hA h1A qU qW ψ hψ = descMap h1 hB h1B qU qW ψ hψ ≫ lvl hA hB hAB qU := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, lvl_fst, descMap_fst, descMap_fst,
      reassoc_of% (lvl_comp h1 hA hB h1A hAB qW)]
  · rw [Category.assoc, Category.assoc, lvl_snd, descMap_snd, reassoc_of% (descMap_snd h1 qU qW ψ hψ hB h1B), lvl_snd]
def stageA : stageD h1 qW ⟶ stageD h1 qU where
  app S := descMap h1 (h1.trans S.unop.2.1) S.unop.2.1 qU qW ψ hψ
  naturality {S T} f := descMap_lvl h1 qU qW ψ hψ (h1.trans T.unop.2.1) (h1.trans S.unop.2.1) T.unop.2.1 S.unop.2.1
    (leOfHom f.unop) |>.symm ▸ rfl
end
end UpperTheory.Cb.StagedBaseChange
end


