-- Prove2me | solution 1 for Scott1980.Neighborhood.Example62Regular.treeLang_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:54.313902+00:00
-- url     : https://prove2.me/submissions/513df375-6c69-4f15-8359-5ee23b93026c

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
import Theorems.hex_0d.hex_2c.Thm_Scott1980_Neighborhood_Example62Regular_select_apply
import Theorems.hex_44.hex_29.Thm_Scott1980_Neighborhood_Example62Regular_select_nil
import Theorems.hex_a7.hex_f6.Thm_Scott1980_Neighborhood_Example62Regular_pos_select
import Theorems.hex_55.hex_82.Thm_Scott1980_Neighborhood_Example62Regular_mem_treeLang
attribute [local simp] Scott1980.Neighborhood.Example62Regular.select_apply
attribute [local simp] Scott1980.Neighborhood.Example62Regular.select_nil
attribute [local simp] Scott1980.Neighborhood.Example62Regular.pos_select
attribute [local simp] Scott1980.Neighborhood.Example62Regular.mem_treeLang

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
namespace Scott1980.Neighborhood.Example62Regular
theorem _root_.solution : Function.Injective (treeLang (n := n)) := by
  intro a a' h
  funext σ
  have hmem : (σ ∈ treeLang a) ↔ (σ ∈ treeLang a') := by rw [h]
  simp only [mem_treeLang] at hmem
  cases ha : a σ <;> cases ha' : a' σ <;> simp_all
end Scott1980.Neighborhood.Example62Regular
