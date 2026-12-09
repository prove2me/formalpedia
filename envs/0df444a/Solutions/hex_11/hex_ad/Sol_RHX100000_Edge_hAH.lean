-- Prove2me | solution 1 for RHX100000.Edge.hAH
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T01:50:13.518497+00:00
-- url     : https://prove2.me/submissions/fbaba8eb-7930-4961-b286-04e6e9472ba8

import Theorems.hex_0f.hex_f2.Thm_H11K_edge_sound_of_split
import Theorems.hex_b7.hex_6d.Thm_RHX100000_Edge_piece_00
import Theorems.hex_98.hex_f1.Thm_RHX100000_Edge_piece_01
import Theorems.hex_07.hex_db.Thm_RHX100000_Edge_piece_02
import Theorems.hex_d9.hex_95.Thm_RHX100000_Edge_piece_03
import Theorems.hex_aa.hex_ed.Thm_RHX100000_Edge_piece_04
import Theorems.hex_24.hex_2f.Thm_RHX100000_Edge_piece_05
import Theorems.hex_75.hex_57.Thm_RHX100000_Edge_piece_06
import Theorems.hex_47.hex_4b.Thm_RHX100000_Edge_piece_07
import Theorems.hex_e8.hex_b7.Thm_RHX100000_Edge_piece_08
import Theorems.hex_e8.hex_a4.Thm_RHX100000_Edge_piece_09
import Theorems.hex_26.hex_88.Thm_RHX100000_Edge_piece_10
import Theorems.hex_15.hex_c6.Thm_RHX100000_Edge_piece_11
import Theorems.hex_d9.hex_6d.Thm_RHX100000_Edge_piece_12
import Theorems.hex_4d.hex_71.Thm_RHX100000_Edge_piece_13
import Theorems.hex_98.hex_13.Thm_RHX100000_Edge_piece_14
import Theorems.hex_51.hex_b2.Thm_RHX100000_Edge_piece_15
import Theorems.hex_66.hex_74.Thm_RHX100000_Edge_piece_16
import Theorems.hex_8c.hex_c8.Thm_RHX100000_Edge_piece_17
import Theorems.hex_e0.hex_12.Thm_RHX100000_Edge_piece_18
import Theorems.hex_de.hex_bc.Thm_RHX100000_Edge_piece_19
import Theorems.hex_6b.hex_16.Thm_RHX100000_Edge_piece_20
import Theorems.hex_bc.hex_dd.Thm_RHX100000_Edge_piece_21
import Theorems.hex_1a.hex_1a.Thm_RHX100000_Edge_piece_22
import Theorems.hex_e3.hex_a3.Thm_RHX100000_Edge_piece_23
import Theorems.hex_6a.hex_08.Thm_RHX100000_Edge_piece_24
import Theorems.hex_7a.hex_d6.Thm_RHX100000_Edge_piece_25
import Theorems.hex_da.hex_d0.Thm_RHX100000_Edge_piece_26
import Theorems.hex_1e.hex_47.Thm_RHX100000_Edge_piece_27
import Theorems.hex_10.hex_d9.Thm_RHX100000_Edge_piece_28
import Theorems.hex_31.hex_d1.Thm_RHX100000_Edge_piece_29
import Theorems.hex_8f.hex_c0.Thm_RHX100000_Edge_piece_30
import Theorems.hex_62.hex_f3.Thm_RHX100000_Edge_piece_31
import Theorems.hex_20.hex_3e.Thm_RHX100000_Edge_piece_32
import Theorems.hex_20.hex_ce.Thm_RHX100000_Edge_piece_33
import Theorems.hex_0c.hex_9c.Thm_RHX100000_Edge_piece_34
import Theorems.hex_8a.hex_71.Thm_RHX100000_Edge_piece_35
import Theorems.hex_c4.hex_d3.Thm_RHX100000_Edge_piece_36
import Theorems.hex_94.hex_c6.Thm_RHX100000_Edge_piece_37
import Theorems.hex_e5.hex_19.Thm_RHX100000_Edge_piece_38
import Theorems.hex_a4.hex_fe.Thm_RHX100000_Edge_piece_39
import Theorems.hex_ff.hex_6e.Thm_RHX100000_Edge_piece_40
import Theorems.hex_9f.hex_95.Thm_RHX100000_Edge_rest
import Theorems.hex_76.hex_0e.Thm_RHX_cellOK_of
import Theorems.hex_e0.hex_ed.Thm_RHX_edgeRest_of
import Theorems.hex_89.hex_99.Thm_RHX_pieceJ_of
import Theorems.hex_dd.hex_3a.Thm_RHX_pieceOK_of
import Theorems.hex_3c.hex_27.Thm_RHX_slabOK_of
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Arb4 Arb4.Q

/-- The horizontal argument change at height 100000, from the per-piece split
    (`H11K.edge_sound_of_split`): one kernel check per octant piece plus one for the rest. -/
theorem RHX100000.Edge.hAH :
    DiffractionCore.argChangeHoriz riemannZeta (100000 : ℝ) 2 (-1) ∈
      Set.Icc RHX100000.Edge.E.Lo.val RHX100000.Edge.E.Hi.val := by
  have hp : ∀ j, j < RHX100000.Edge.E.m → H11K.pieceJ RHX100000.Edge.E j = true := by
    intro j hj
    have hm : RHX100000.Edge.E.m = 41 := rfl
    rw [hm] at hj
    interval_cases j
    · exact RHX100000.Edge.piece_00
    · exact RHX100000.Edge.piece_01
    · exact RHX100000.Edge.piece_02
    · exact RHX100000.Edge.piece_03
    · exact RHX100000.Edge.piece_04
    · exact RHX100000.Edge.piece_05
    · exact RHX100000.Edge.piece_06
    · exact RHX100000.Edge.piece_07
    · exact RHX100000.Edge.piece_08
    · exact RHX100000.Edge.piece_09
    · exact RHX100000.Edge.piece_10
    · exact RHX100000.Edge.piece_11
    · exact RHX100000.Edge.piece_12
    · exact RHX100000.Edge.piece_13
    · exact RHX100000.Edge.piece_14
    · exact RHX100000.Edge.piece_15
    · exact RHX100000.Edge.piece_16
    · exact RHX100000.Edge.piece_17
    · exact RHX100000.Edge.piece_18
    · exact RHX100000.Edge.piece_19
    · exact RHX100000.Edge.piece_20
    · exact RHX100000.Edge.piece_21
    · exact RHX100000.Edge.piece_22
    · exact RHX100000.Edge.piece_23
    · exact RHX100000.Edge.piece_24
    · exact RHX100000.Edge.piece_25
    · exact RHX100000.Edge.piece_26
    · exact RHX100000.Edge.piece_27
    · exact RHX100000.Edge.piece_28
    · exact RHX100000.Edge.piece_29
    · exact RHX100000.Edge.piece_30
    · exact RHX100000.Edge.piece_31
    · exact RHX100000.Edge.piece_32
    · exact RHX100000.Edge.piece_33
    · exact RHX100000.Edge.piece_34
    · exact RHX100000.Edge.piece_35
    · exact RHX100000.Edge.piece_36
    · exact RHX100000.Edge.piece_37
    · exact RHX100000.Edge.piece_38
    · exact RHX100000.Edge.piece_39
    · exact RHX100000.Edge.piece_40
  have h := H11K.edge_sound_of_split RHX100000.Edge.E RHX100000.Edge.rest hp
  have hT : RHX100000.Edge.E.T = (100000 : ℝ) := by
    simp [Arb4.EdgeD.T, RHX100000.Edge.E]
  rw [hT] at h
  exact h
open Arb4 Arb4.Q in
theorem solution :
    DiffractionCore.argChangeHoriz riemannZeta (100000 : ℝ) 2 (-1) ∈
      Set.Icc RHX100000.Edge.E.Lo.val RHX100000.Edge.E.Hi.val := by
  apply RHX100000.Edge.hAH <;> assumption
