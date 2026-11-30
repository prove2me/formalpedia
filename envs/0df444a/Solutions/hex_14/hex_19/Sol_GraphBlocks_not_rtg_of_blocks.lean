-- Prove2me | solution 1 for GraphBlocks.not_rtg_of_blocks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:19:54.529302+00:00
-- url     : https://prove2.me/submissions/8e7e7313-9c99-4e18-9121-6fb8988049da

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_3e.hex_07.Thm_GraphBlocks_exists_walk_of_rtg
public import Theorems.hex_9f.hex_f8.Thm_GraphBlocks_IsNonseparable_sconn
public import Theorems.hex_cb.hex_c7.Thm_GraphBlocks_IsNonseparable_sconn_diff
public import Theorems.hex_81.hex_44.Thm_GraphBlocks_IsBlock_eq_of_mem_of_mem
public import Theorems.hex_e1.hex_bb.Thm_GraphBlocks_exists_adj_of_sconn
public import Theorems.hex_b9.hex_95.Thm_GraphBlocks_IsBlock_support_subset
public import Theorems.hex_7c.hex_11.Thm_BrooksTheorem_Aux_mem_nb
public import Theorems.hex_6b.hex_f3.Thm_BrooksTheorem_Aux_restr_adj
public import Theorems.hex_9d.hex_aa.Thm_ErdosRubinTaylor_SConn_rtg
public import Theorems.hex_dc.hex_e5.Thm_ErdosRubinTaylor_rtg_mono
attribute [local simp] BrooksTheorem.Aux.mem_nb
attribute [local simp] BrooksTheorem.Aux.restr_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution [Finite V] {B B' : Set V} (hB : IsBlock G B) (hB' : IsBlock G B')
    (hne : B ≠ B') {v a b : V} (hvB : v ∈ B) (hvB' : v ∈ B') (haB : a ∈ B) (hav : a ≠ v)
    (hbB' : b ∈ B') (hbv : b ≠ v) : ¬ Relation.ReflTransGen (adjIn G {v}ᶜ) a b := by
  classical
  intro h
  obtain ⟨c, hcB, hvc⟩ := exists_adj_of_sconn hB.1.sconn hvB haB hav
  have hcv : c ≠ v := (G.ne_of_adj hvc).symm
  have hBv := hB.1.sconn_diff v ⟨a, haB, hav⟩
  have hca : Relation.ReflTransGen (adjIn G {v}ᶜ) c a :=
    rtg_mono (fun x hx => hx.2) (hBv.rtg ⟨hcB, hcv⟩ ⟨haB, hav⟩)
  obtain ⟨p, hp⟩ := exists_walk_of_rtg (hca.trans h) hcv
  have hq : (Walk.cons hvc p.bypass).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨p.bypass_isPath, fun hm => hp v (p.support_bypass_subset_support hm) rfl⟩
  have hcB' := hB'.support_subset hvB' hbB' hbv.symm _ hq c (by simp)
  exact hcv (by_contra fun h' => hne (hB.eq_of_mem_of_mem hB' hcB hcB' hvB hvB' h'))
end GraphBlocks
