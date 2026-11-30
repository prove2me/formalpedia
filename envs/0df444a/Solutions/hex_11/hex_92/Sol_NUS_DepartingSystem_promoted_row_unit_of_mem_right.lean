-- Prove2me | solution 1 for NUS.DepartingSystem.promoted_row_unit_of_mem_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:26:21.311583+00:00
-- url     : https://prove2.me/submissions/6a3f131c-cfa9-4f0f-a83c-5feded1192bd

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_16.hex_89.Thm_NUS_unitRelation_restrict_at_one
import Theorems.hex_bc.hex_e0.Thm_NUS_departingLive_anchor_of_mem_right
import Theorems.hex_08.hex_48.Thm_NUS_liveLabels_card_le_two
import Theorems.hex_91.hex_11.Thm_NUS_liveLabels_departing_ne
import Theorems.hex_f2.hex_60.Thm_NUS_CompressionState_projectedRow_live
import Theorems.hex_b7.hex_ac.Thm_NUS_DepartingSystem_row_unit_of_mem_right

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.DepartingSystem
theorem _root_.solution (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (hmem : e.1.2 ∈ D.liveType e) (T : Finset V) (hiT : e.1.1 ∉ T) :
    IsUnitRelation (fun v : {v : V // v ∉ T} =>
      (st.promote T).basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inr v)) := by
  have hu := D.row_unit_of_mem_right st e hmem
  have hi : st.basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inr e.1.1) = 1 := by
    change st.projectedRow (D.t e) (Sum.inr e.1.1) = 1
    rw [congrFun (st.projectedRow_live e.2 (D.mem_rectangle e)) e.1.1]
    exact departingLive_anchor_of_mem_right e.1.1 e.1.2 (D.liveType e) e.2
      (liveLabels_card_le_two st.blocks _) hmem
      (liveLabels_departing_ne st.blocks e.2 (D.leaves_rectangle e))
  have hr := unitRelation_restrict_at_one e.1.1 hu hi T hiT
  rw [show (fun v : {v : V // v ∉ T} =>
      (st.promote T).basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inr v)) =
      (fun v => st.basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inr v.1)) by
        funext v
        exact st.promote_live_coord_row T (D.row e) v]
  exact hr
end NUS.DepartingSystem
