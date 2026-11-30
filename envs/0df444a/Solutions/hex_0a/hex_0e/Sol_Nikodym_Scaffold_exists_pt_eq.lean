-- Prove2me | solution 1 for Nikodym.Scaffold.exists_pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:34:41.801132+00:00
-- url     : https://prove2.me/submissions/d0f37319-aa1a-4722-b478-61792b2f8f6e

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_c3.hex_e0.Thm_Nikodym_Scaffold_pt_castSucc
import Theorems.hex_59.hex_b5.Thm_Nikodym_Scaffold_pt_last
import Theorems.hex_a2.hex_9f.Thm_Nikodym_Scaffold_mem_ptSet
import Theorems.hex_be.hex_7e.Thm_Nikodym_Params_D_one
import Theorems.hex_bf.hex_02.Thm_Nikodym_Params_D_zero
import Theorems.hex_03.hex_3d.Thm_Nikodym_Scaffold_D_cons_succ
import Theorems.hex_cd.hex_fc.Thm_Nikodym_Scaffold_D_cons_zero
import Theorems.hex_06.hex_34.Thm_Nikodym_Scaffold_D_zero
import Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
import Theorems.hex_88.hex_a6.Thm_Nikodym_Scaffold_radix_apply
attribute [local simp] Nikodym.Params.D_one
attribute [local simp] Nikodym.Params.D_zero
attribute [local simp] Nikodym.Scaffold.D_cons_succ
attribute [local simp] Nikodym.Scaffold.D_cons_zero
attribute [local simp] Nikodym.Scaffold.D_zero
attribute [local simp] Nikodym.Scaffold.coe_boxFinset
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.mem_boxFinset
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff
attribute [local simp] Nikodym.Scaffold.radix_apply


attribute [local simp] Nikodym.Scaffold.pt_castSucc
attribute [local simp] Nikodym.Scaffold.pt_last

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R F : Type*} [CommRing R] [Field F]
variable (φ : R →+* F) {n q k : ℕ}
variable [DecidableEq F]
namespace Nikodym.Scaffold
theorem _root_.solution {A : Finset R} {B : Finset (Fin k → R)} {u : Fin (k + 1) → F}
    (hu : u ∈ ptSet φ n q k A B) :
    ∃ a w : Fin k → R, a ∈ (Fintype.piFinset fun _ ↦ A) ∧ w ∈ B ∧ pt φ n q k a w = u := by
  rw [mem_ptSet] at hu
  obtain ⟨h1, h2⟩ := hu
  have h1' : ∀ i : Fin k, ∃ x ∈ A, φ x = u (Fin.castSucc i) := fun i ↦
    Finset.mem_image.mp (h1 i)
  choose a ha hφa using h1'
  obtain ⟨w, hw, hφw⟩ := Finset.mem_image.mp h2
  refine ⟨a, w, Fintype.mem_piFinset.mpr ha, hw, ?_⟩
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [pt_last, ← hφw]
    rfl
  · rw [pt_castSucc, hφa]
end Nikodym.Scaffold
