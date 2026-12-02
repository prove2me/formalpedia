-- Prove2me | Definitions.hex_4b.hex_70.Def_sudoku16_xor_fifteen_panel_clause_satisfied
-- name    : sudoku16_xor_fifteen_panel_clause_satisfied
-- status  : Definition
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T08:58:35.512463+00:00
-- url     : https://prove2.me/theorems/4b7027a3-b00a-5d0f-bbb4-119047e4e899
-- title:
--   Clause satisfaction for the fifteen-panel Sudoku obstruction
-- statement:
--   For any proposed set of revealed cells, this predicate says that its truth assignment satisfies the indexed clause of the finite refutation. All 245,102 clauses are included. The initial 11,023 clauses encode the panel patterns and local Sudoku changes. The last clause is empty.
-- source:
--   https://prove2.me/theorems/52f589bf-e9bc-5738-97ca-3f77b7879439

import Definitions.hex_4f.hex_38.Def_sudoku16_xor_fifteen_panel_clauses_00
import Definitions.hex_5f.hex_0d.Def_sudoku16_xor_fifteen_panel_clauses_01
import Definitions.hex_cb.hex_9d.Def_sudoku16_xor_fifteen_panel_clauses_02
import Definitions.hex_b7.hex_1e.Def_sudoku16_xor_fifteen_panel_clauses_03
import Definitions.hex_ea.hex_ce.Def_sudoku16_xor_fifteen_panel_clauses_04
import Definitions.hex_33.hex_33.Def_sudoku16_xor_fifteen_panel_clauses_05
import Definitions.hex_70.hex_70.Def_sudoku16_xor_fifteen_panel_clauses_06
import Definitions.hex_1b.hex_37.Def_sudoku16_xor_fifteen_panel_clauses_07
import Definitions.hex_01.hex_6a.Def_sudoku16_xor_fifteen_panel_clauses_08
import Definitions.hex_2e.hex_87.Def_sudoku16_xor_fifteen_panel_clauses_09
import Definitions.hex_a5.hex_1f.Def_sudoku16_xor_fifteen_panel_clauses_10
import Definitions.hex_b2.hex_95.Def_sudoku16_xor_fifteen_panel_clauses_11
import Definitions.hex_b1.hex_ca.Def_sudoku16_xor_fifteen_panel_clauses_12
import Definitions.hex_e2.hex_95.Def_sudoku16_xor_fifteen_panel_clauses_13
import Definitions.hex_77.hex_88.Def_sudoku16_xor_fifteen_panel_clauses_14
import Definitions.hex_36.hex_45.Def_sudoku16_xor_fifteen_panel_clauses_15
import Definitions.hex_4a.hex_0b.Def_sudoku16_xor_fifteen_panel_clauses_16
import Definitions.hex_05.hex_e4.Def_sudoku16_xor_fifteen_panel_clauses_17
import Definitions.hex_cb.hex_6e.Def_sudoku16_xor_fifteen_panel_clauses_18
import Definitions.hex_68.hex_3f.Def_sudoku16_xor_fifteen_panel_clauses_19
import Definitions.hex_43.hex_db.Def_sudoku16_xor_fifteen_panel_clauses_20
import Definitions.hex_82.hex_17.Def_sudoku16_xor_fifteen_panel_clauses_21
import Definitions.hex_ba.hex_83.Def_sudoku16_xor_fifteen_panel_clauses_22
import Definitions.hex_d6.hex_6a.Def_sudoku16_xor_fifteen_panel_clauses_23
import Definitions.hex_a1.hex_54.Def_sudoku16_xor_fifteen_panel_clauses_24
import Definitions.hex_1d.hex_f9.Def_sudoku16_xor_fifteen_panel_clauses_25
import Definitions.hex_77.hex_6f.Def_sudoku16_xor_fifteen_panel_clauses_26
import Definitions.hex_34.hex_26.Def_sudoku16_xor_fifteen_panel_clauses_27
import Definitions.hex_9b.hex_fd.Def_sudoku16_xor_fifteen_panel_clauses_28
import Definitions.hex_39.hex_e2.Def_sudoku16_xor_fifteen_panel_clauses_29
import Definitions.hex_40.hex_7e.Def_sudoku16_xor_fifteen_panel_clauses_30
import Definitions.hex_93.hex_32.Def_sudoku16_xor_fifteen_panel_clauses_31
import Definitions.hex_3c.hex_7f.Def_sudoku16_xor_fifteen_panel_clauses_32
import Definitions.hex_7b.hex_fe.Def_sudoku16_xor_fifteen_panel_clauses_33
import Definitions.hex_67.hex_b4.Def_sudoku16_xor_fifteen_panel_clauses_34
import Definitions.hex_4d.hex_76.Def_sudoku16_xor_fifteen_panel_clauses_35
import Definitions.hex_43.hex_38.Def_sudoku16_xor_fifteen_panel_clauses_36
import Definitions.hex_7f.hex_bb.Def_sudoku16_xor_fifteen_panel_clauses_37
import Definitions.hex_ed.hex_28.Def_sudoku16_xor_fifteen_panel_clauses_38
import Definitions.hex_f7.hex_d8.Def_sudoku16_xor_fifteen_panel_clauses_39
import Definitions.hex_2b.hex_44.Def_sudoku16_xor_fifteen_panel_clauses_40
import Definitions.hex_4f.hex_74.Def_sudoku16_xor_fifteen_panel_clauses_41
import Definitions.hex_1c.hex_cc.Def_sudoku16_xor_fifteen_panel_clauses_42
import Definitions.hex_1d.hex_e6.Def_sudoku16_xor_fifteen_panel_clauses_43
import Definitions.hex_1e.hex_54.Def_sudoku16_xor_fifteen_panel_clauses_44
import Definitions.hex_10.hex_e2.Def_sudoku16_xor_fifteen_panel_clauses_45
import Definitions.hex_24.hex_1e.Def_sudoku16_xor_fifteen_panel_clauses_46
import Definitions.hex_8f.hex_24.Def_sudoku16_xor_fifteen_panel_clauses_47
import Definitions.hex_5f.hex_86.Def_sudoku16_xor_fifteen_panel_clauses_48
import Definitions.hex_a1.hex_47.Def_sudoku16_xor_fifteen_panel_clauses_49
import Definitions.hex_f9.hex_e2.Def_sudoku16_xor_fifteen_panel_clauses_50
import Definitions.hex_27.hex_5e.Def_sudoku16_xor_fifteen_panel_clauses_51
import Definitions.hex_51.hex_b4.Def_sudoku16_xor_fifteen_panel_clauses_52
import Definitions.hex_01.hex_76.Def_sudoku16_xor_fifteen_panel_clauses_53
import Definitions.hex_9b.hex_37.Def_sudoku16_xor_fifteen_panel_clauses_54
import Definitions.hex_1d.hex_c9.Def_sudoku16_xor_fifteen_panel_clauses_55
import Definitions.hex_20.hex_12.Def_sudoku16_xor_fifteen_panel_clauses_56
import Definitions.hex_f3.hex_5b.Def_sudoku16_xor_fifteen_panel_clauses_57
import Definitions.hex_5a.hex_77.Def_sudoku16_xor_fifteen_panel_clauses_58
import Definitions.hex_20.hex_b1.Def_sudoku16_xor_fifteen_panel_clauses_59

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace Xor84Case

def get (i : Nat) := (if i<122880 then (if i<61440 then (if i<28672 then (if i<12288 then (if i<4096 then clause0 i else (if i<8192 then clause4096 i else clause8192 i)) else (if i<20480 then (if i<16384 then clause12288 i else clause16384 i) else (if i<24576 then clause20480 i else clause24576 i))) else (if i<45056 then (if i<36864 then (if i<32768 then clause28672 i else clause32768 i) else (if i<40960 then clause36864 i else clause40960 i)) else (if i<53248 then (if i<49152 then clause45056 i else clause49152 i) else (if i<57344 then clause53248 i else clause57344 i)))) else (if i<90112 then (if i<73728 then (if i<65536 then clause61440 i else (if i<69632 then clause65536 i else clause69632 i)) else (if i<81920 then (if i<77824 then clause73728 i else clause77824 i) else (if i<86016 then clause81920 i else clause86016 i))) else (if i<106496 then (if i<98304 then (if i<94208 then clause90112 i else clause94208 i) else (if i<102400 then clause98304 i else clause102400 i)) else (if i<114688 then (if i<110592 then clause106496 i else clause110592 i) else (if i<118784 then clause114688 i else clause118784 i))))) else (if i<184320 then (if i<151552 then (if i<135168 then (if i<126976 then clause122880 i else (if i<131072 then clause126976 i else clause131072 i)) else (if i<143360 then (if i<139264 then clause135168 i else clause139264 i) else (if i<147456 then clause143360 i else clause147456 i))) else (if i<167936 then (if i<159744 then (if i<155648 then clause151552 i else clause155648 i) else (if i<163840 then clause159744 i else clause163840 i)) else (if i<176128 then (if i<172032 then clause167936 i else clause172032 i) else (if i<180224 then clause176128 i else clause180224 i)))) else (if i<212992 then (if i<196608 then (if i<188416 then clause184320 i else (if i<192512 then clause188416 i else clause192512 i)) else (if i<204800 then (if i<200704 then clause196608 i else clause200704 i) else (if i<208896 then clause204800 i else clause208896 i))) else (if i<229376 then (if i<221184 then (if i<217088 then clause212992 i else clause217088 i) else (if i<225280 then clause221184 i else clause225280 i)) else (if i<237568 then (if i<233472 then clause229376 i else clause233472 i) else (if i<241664 then clause237568 i else clause241664 i))))))
end Xor84Case

def sudoku16_xor_fifteen_panel_clause_satisfied (truth : Nat → Prop) (i : Nat) : Prop :=
  ∃ v < 512, (Xor84Case.get i).testBit v = true ∧
    (if v < 256 then truth v else ¬truth (v-256))


