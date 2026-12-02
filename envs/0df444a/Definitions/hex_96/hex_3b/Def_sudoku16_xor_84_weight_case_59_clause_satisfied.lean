-- Prove2me | Definitions.hex_96.hex_3b.Def_sudoku16_xor_84_weight_case_59_clause_satisfied
-- name    : sudoku16_xor_84_weight_case_59_clause_satisfied
-- status  : Definition
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T13:09:59.439093+00:00
-- url     : https://prove2.me/theorems/963b3a84-3b97-54c2-af24-e62fbbf9219e
-- title:
--   Clause satisfaction for XOR Sudoku weight case 59
-- statement:
--   The truth assignment on the 880 cell and counting variables satisfies the indexed clause of the normalized 84-clue refutation. The first 21,016 clauses encode the allowed board placements. The last of the 215,601 clauses is empty.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_1f.hex_05.Def_sudoku16_xor_84_weight_case_59_clauses_000
import Definitions.hex_bf.hex_b9.Def_sudoku16_xor_84_weight_case_59_clauses_001
import Definitions.hex_1a.hex_f4.Def_sudoku16_xor_84_weight_case_59_clauses_002
import Definitions.hex_d2.hex_be.Def_sudoku16_xor_84_weight_case_59_clauses_003
import Definitions.hex_3c.hex_a7.Def_sudoku16_xor_84_weight_case_59_clauses_004
import Definitions.hex_49.hex_6a.Def_sudoku16_xor_84_weight_case_59_clauses_005
import Definitions.hex_ac.hex_93.Def_sudoku16_xor_84_weight_case_59_clauses_006
import Definitions.hex_68.hex_82.Def_sudoku16_xor_84_weight_case_59_clauses_007
import Definitions.hex_96.hex_bc.Def_sudoku16_xor_84_weight_case_59_clauses_008
import Definitions.hex_b4.hex_16.Def_sudoku16_xor_84_weight_case_59_clauses_009
import Definitions.hex_c1.hex_6e.Def_sudoku16_xor_84_weight_case_59_clauses_010
import Definitions.hex_96.hex_1c.Def_sudoku16_xor_84_weight_case_59_clauses_011
import Definitions.hex_09.hex_ba.Def_sudoku16_xor_84_weight_case_59_clauses_012
import Definitions.hex_59.hex_3a.Def_sudoku16_xor_84_weight_case_59_clauses_013
import Definitions.hex_54.hex_c7.Def_sudoku16_xor_84_weight_case_59_clauses_014
import Definitions.hex_1b.hex_b5.Def_sudoku16_xor_84_weight_case_59_clauses_015
import Definitions.hex_d7.hex_de.Def_sudoku16_xor_84_weight_case_59_clauses_016
import Definitions.hex_f8.hex_ce.Def_sudoku16_xor_84_weight_case_59_clauses_017
import Definitions.hex_c9.hex_58.Def_sudoku16_xor_84_weight_case_59_clauses_018
import Definitions.hex_bb.hex_74.Def_sudoku16_xor_84_weight_case_59_clauses_019
import Definitions.hex_e5.hex_32.Def_sudoku16_xor_84_weight_case_59_clauses_020
import Definitions.hex_54.hex_5b.Def_sudoku16_xor_84_weight_case_59_clauses_021
import Definitions.hex_06.hex_b0.Def_sudoku16_xor_84_weight_case_59_clauses_022
import Definitions.hex_30.hex_c6.Def_sudoku16_xor_84_weight_case_59_clauses_023
import Definitions.hex_1f.hex_19.Def_sudoku16_xor_84_weight_case_59_clauses_024
import Definitions.hex_02.hex_65.Def_sudoku16_xor_84_weight_case_59_clauses_025
import Definitions.hex_ec.hex_50.Def_sudoku16_xor_84_weight_case_59_clauses_026
import Definitions.hex_dd.hex_14.Def_sudoku16_xor_84_weight_case_59_clauses_027
import Definitions.hex_62.hex_d0.Def_sudoku16_xor_84_weight_case_59_clauses_028
import Definitions.hex_45.hex_02.Def_sudoku16_xor_84_weight_case_59_clauses_029
import Definitions.hex_2d.hex_26.Def_sudoku16_xor_84_weight_case_59_clauses_030
import Definitions.hex_eb.hex_f3.Def_sudoku16_xor_84_weight_case_59_clauses_031
import Definitions.hex_b7.hex_9d.Def_sudoku16_xor_84_weight_case_59_clauses_032
import Definitions.hex_52.hex_83.Def_sudoku16_xor_84_weight_case_59_clauses_033
import Definitions.hex_92.hex_05.Def_sudoku16_xor_84_weight_case_59_clauses_034
import Definitions.hex_6a.hex_67.Def_sudoku16_xor_84_weight_case_59_clauses_035
import Definitions.hex_ac.hex_e8.Def_sudoku16_xor_84_weight_case_59_clauses_036
import Definitions.hex_c5.hex_22.Def_sudoku16_xor_84_weight_case_59_clauses_037
import Definitions.hex_6b.hex_a2.Def_sudoku16_xor_84_weight_case_59_clauses_038
import Definitions.hex_0b.hex_19.Def_sudoku16_xor_84_weight_case_59_clauses_039
import Definitions.hex_f7.hex_04.Def_sudoku16_xor_84_weight_case_59_clauses_040
import Definitions.hex_fa.hex_73.Def_sudoku16_xor_84_weight_case_59_clauses_041
import Definitions.hex_2e.hex_26.Def_sudoku16_xor_84_weight_case_59_clauses_042
import Definitions.hex_98.hex_d8.Def_sudoku16_xor_84_weight_case_59_clauses_043
import Definitions.hex_d7.hex_08.Def_sudoku16_xor_84_weight_case_59_clauses_044
import Definitions.hex_8b.hex_a2.Def_sudoku16_xor_84_weight_case_59_clauses_045
import Definitions.hex_18.hex_04.Def_sudoku16_xor_84_weight_case_59_clauses_046
import Definitions.hex_d2.hex_7a.Def_sudoku16_xor_84_weight_case_59_clauses_047
import Definitions.hex_94.hex_26.Def_sudoku16_xor_84_weight_case_59_clauses_048
import Definitions.hex_73.hex_6b.Def_sudoku16_xor_84_weight_case_59_clauses_049
import Definitions.hex_30.hex_4d.Def_sudoku16_xor_84_weight_case_59_clauses_050
import Definitions.hex_85.hex_18.Def_sudoku16_xor_84_weight_case_59_clauses_051
import Definitions.hex_76.hex_4e.Def_sudoku16_xor_84_weight_case_59_clauses_052

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace Xor84PublicWhole59

def get (i : Nat) := (if i<106496 then (if i<53248 then (if i<24576 then (if i<12288 then (if i<4096 then clause0 i else (if i<8192 then clause4096 i else clause8192 i)) else (if i<16384 then clause12288 i else (if i<20480 then clause16384 i else clause20480 i))) else (if i<36864 then (if i<28672 then clause24576 i else (if i<32768 then clause28672 i else clause32768 i)) else (if i<45056 then (if i<40960 then clause36864 i else clause40960 i) else (if i<49152 then clause45056 i else clause49152 i)))) else (if i<77824 then (if i<65536 then (if i<57344 then clause53248 i else (if i<61440 then clause57344 i else clause61440 i)) else (if i<69632 then clause65536 i else (if i<73728 then clause69632 i else clause73728 i))) else (if i<90112 then (if i<81920 then clause77824 i else (if i<86016 then clause81920 i else clause86016 i)) else (if i<98304 then (if i<94208 then clause90112 i else clause94208 i) else (if i<102400 then clause98304 i else clause102400 i))))) else (if i<159744 then (if i<131072 then (if i<118784 then (if i<110592 then clause106496 i else (if i<114688 then clause110592 i else clause114688 i)) else (if i<122880 then clause118784 i else (if i<126976 then clause122880 i else clause126976 i))) else (if i<143360 then (if i<135168 then clause131072 i else (if i<139264 then clause135168 i else clause139264 i)) else (if i<151552 then (if i<147456 then clause143360 i else clause147456 i) else (if i<155648 then clause151552 i else clause155648 i)))) else (if i<188416 then (if i<172032 then (if i<163840 then clause159744 i else (if i<167936 then clause163840 i else clause167936 i)) else (if i<180224 then (if i<176128 then clause172032 i else clause176128 i) else (if i<184320 then clause180224 i else clause184320 i))) else (if i<200704 then (if i<192512 then clause188416 i else (if i<196608 then clause192512 i else clause196608 i)) else (if i<208896 then (if i<204800 then clause200704 i else clause204800 i) else (if i<212992 then clause208896 i else clause212992 i))))))
end Xor84PublicWhole59

def sudoku16_xor_84_weight_case_59_clause_satisfied (truth : Nat → Prop) (i : Nat) : Prop :=
  ∃ v < 1760, (Xor84PublicWhole59.get i).testBit v=true ∧ (if v<880 then truth v else ¬truth (v-880))


