-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise516.tElt_mem_cone_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:09:57.377965+00:00
-- url     : https://prove2.me/submissions/f3630a74-7564-4e4d-899f-d526ef332c21

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Theorems.hex_81.hex_53.Thm_P2M_Scott1980_Neighborhood_Exercise516_iterElem_zero__fe099b7f9df4
import Theorems.hex_0c.hex_9e.Thm_Scott1980_Neighborhood_Exercise516_iterElem_succ_eq
import Theorems.hex_6d.hex_ea.Thm_Scott1980_Neighborhood_Exercise516_tmList_length
import Theorems.hex_fd.hex_65.Thm_Scott1980_Neighborhood_Exercise516_tmList_prefix
import Theorems.hex_7f.hex_e8.Thm_Scott1980_Neighborhood_Exercise516_expand_iterate_eq
import Theorems.hex_d7.hex_43.Thm_Scott1980_Neighborhood_Exercise516_strBot_mem_cone
import Theorems.hex_8c.hex_ce.Thm_Scott1980_Neighborhood_Exercise516_cone_univ_iff
import Theorems.hex_66.hex_b8.Thm_Scott1980_Neighborhood_Exercise516_tmList_le_tElt
import Theorems.hex_8d.hex_d8.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_eq_iSupDirected
import Theorems.hex_74.hex_7e.Thm_Scott1980_Neighborhood_Example44_C_master
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_ed.hex_74.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iSupDirected
attribute [local simp] Scott1980.Neighborhood.Example44.C_master



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution (σ : Str) : tElt.mem (cone σ) ↔ σ = tmList σ.length := by
  constructor
  · intro hσ
    rw [show tElt = tmOp.fixElement from rfl, tmOp.fixElement_eq_iSupDirected,
      mem_iSupDirected] at hσ
    obtain ⟨n, hn⟩ := hσ
    -- `σ` is a prefix of some Thue–Morse prefix `tmList N`.
    obtain ⟨N, hpre⟩ : ∃ N, σ <+: tmList N := by
      cases n with
      | zero =>
        rw [iterElem_zero', mem_bot, C_master, cone_univ_iff] at hn
        exact ⟨0, by rw [hn]; exact List.nil_prefix⟩
      | succ k =>
        rw [iterElem_succ_eq, strBot_mem_cone, expand_iterate_eq] at hn
        exact ⟨2 ^ k, hn⟩
    -- Both `σ` and `tmList σ.length` are the length-`σ.length` prefix of `tmList N`.
    have hlen : σ.length ≤ N := hpre.length_le.trans_eq (tmList_length _)
    have h1 : σ = (tmList N).take σ.length := List.prefix_iff_eq_take.mp hpre
    have h2 : tmList σ.length = (tmList N).take σ.length := by
      have := List.prefix_iff_eq_take.mp (tmList_prefix hlen)
      rwa [tmList_length] at this
    exact h1.trans h2.symm
  · intro hσ
    have h := tmList_le_tElt σ.length
    have hmem : (strBot (tmList σ.length)).mem (cone σ) :=
      strBot_mem_cone.mpr (hσ ▸ List.prefix_rfl)
    exact h _ hmem
end Scott1980.Neighborhood.Exercise516
