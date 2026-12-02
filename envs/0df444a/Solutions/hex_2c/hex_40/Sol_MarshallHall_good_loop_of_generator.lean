-- Prove2me | solution 1 for MarshallHall.good_loop_of_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:11:29.118528+00:00
-- url     : https://prove2.me/submissions/8114f2c1-5abf-4c86-9bf2-76592a33ada4

import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Definitions.hex_c9.hex_60.Def_MarshallHall_Completion
import Theorems.hex_c0.hex_5e.Thm_MarshallHall_good_tree_path
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_87.hex_a7.Thm_MarshallHall_actionStates_cons
import Theorems.hex_88.hex_8a.Thm_MarshallHall_actionStates_nil
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
import Theorems.hex_36.hex_a8.Thm_MarshallHall_forgetSubquiverPath_cons
import Theorems.hex_e0.hex_14.Thm_MarshallHall_forgetSubquiverPath_nil
import Theorems.hex_d3.hex_af.Thm_MarshallHall_leftMulEquiv_inv_apply
import Theorems.hex_00.hex_6d.Thm_MarshallHall_leftMulEquiv_mul
import Theorems.hex_8b.hex_63.Thm_MarshallHall_rightMulEquiv_mk
import Theorems.hex_70.hex_59.Thm_MarshallHall_symPathHom_nil
import Theorems.hex_11.hex_62.Thm_MarshallHall_wordValue_cons
import Theorems.hex_97.hex_e2.Thm_MarshallHall_wordValue_eq_freeGroup_mk
import Theorems.hex_ac.hex_16.Thm_MarshallHall_wordValue_nil
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.actionStates_cons
attribute [local simp] MarshallHall.actionStates_nil
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.forgetSubquiverPath_cons
attribute [local simp] MarshallHall.forgetSubquiverPath_nil
attribute [local simp] MarshallHall.rightMulEquiv_mk
attribute [local simp] MarshallHall.symPathHom_nil
attribute [local simp] MarshallHall.wordValue_cons
attribute [local simp] MarshallHall.wordValue_eq_freeGroup_mk
attribute [local simp] MarshallHall.wordValue_nil



set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {α : Type u} [DecidableEq α]
set_option backward.isDefEq.respectTransparency false
namespace MarshallHall
theorem _root_.solution
    {O : Type u} [MulAction (FreeGroup α) O]
    [IsFreeGroupoid (ActionCategory (FreeGroup α) O)]
    (H : Subgroup (FreeGroup α)) (q : O → LeftCosetQuotient H)
    (P : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators
      (ActionCategory (FreeGroup α) O))))
    (r : P)
    [@RootedConnected (WideSubquiver.toType
      (Symmetrify (IsFreeGroupoid.Generators (ActionCategory (FreeGroup α) O))) P)
      P.quiver r]
    (hP : ∀ {a b} (f : a ⟶ b), f ∈ P a b → goodSymmetricEdge H q f)
    {a b : IsFreeGroupoid.Generators (ActionCategory (FreeGroup α) O)}
    (e : a ⟶ b) (he : goodGeneratorEdge H q e) :
    let T := flatGeodesicSubtree P r
    leftMulEquiv H
        (IsFreeGroupoid.SpanningTree.loopOfHom T
          (IsFreeGroupoid.of e)).val (q (root T).back) = q (root T).back := by
  let T := flatGeodesicSubtree P r
  have hT : ∀ {a b} (f : a ⟶ b), f ∈ T a b →
      goodSymmetricEdge H q f := by
    intro a b f hf
    rcases hf with ⟨hf, p, hp⟩
    exact hP f hf
  have ha : leftMulEquiv H
      (IsFreeGroupoid.SpanningTree.treeHom T a).val
      (q (root T).back) = q a.back := by
    rw [IsFreeGroupoid.SpanningTree.treeHom_eq T
      (default : Path (root T) a)]
    exact good_tree_path H q T hT default
  have hb : leftMulEquiv H
      (IsFreeGroupoid.SpanningTree.treeHom T b).val
      (q (root T).back) = q b.back := by
    rw [IsFreeGroupoid.SpanningTree.treeHom_eq T
      (default : Path (root T) b)]
    exact good_tree_path H q T hT default
  have hinv : leftMulEquiv H
      (CategoryTheory.inv (IsFreeGroupoid.SpanningTree.treeHom T b)).val
      (q b.back) = q (root T).back := by
    have h := congrArg
      (leftMulEquiv H
        ((IsFreeGroupoid.SpanningTree.treeHom T b).val)⁻¹) hb
    rw [leftMulEquiv_inv_apply] at h
    rw [← CategoryTheory.Groupoid.inv_eq_inv]
    exact h.symm
  simp only [IsFreeGroupoid.SpanningTree.loopOfHom]
  simp only [ActionCategory.comp_val]
  rw [leftMulEquiv_mul, leftMulEquiv_mul, ha, he, hinv]
end MarshallHall
