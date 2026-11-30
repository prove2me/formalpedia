-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:29:56.507197+00:00
-- url     : https://prove2.me/submissions/83c2a921-cf0a-4872-abe9-6dadb83e2c78

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_99.hex_8e.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part10
import Theorems.hex_d5.hex_bb.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_4_5
import Theorems.hex_a4.hex_a9.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_4_6
import Theorems.hex_9e.hex_51.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_4_7
import Theorems.hex_75.hex_5d.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_4_8
import Theorems.hex_d9.hex_fe.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_4_9

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution (third : Fin 10)
    (hlt : (4 : Fin 10) < third) :
    sourceTripleCoefficient 2 4 third = cubicGateCoefficient 2 4 third := by
  fin_cases third
  · change (4 : Nat) < 0 at hlt
    omega
  · change (4 : Nat) < 1 at hlt
    omega
  · change (4 : Nat) < 2 at hlt
    omega
  · change (4 : Nat) < 3 at hlt
    omega
  · change (4 : Nat) < 4 at hlt
    omega
  · exact sourceCoefficient_triple_2_4_5
  · exact sourceCoefficient_triple_2_4_6
  · exact sourceCoefficient_triple_2_4_7
  · exact sourceCoefficient_triple_2_4_8
  · exact sourceCoefficient_triple_2_4_9
end QEC.Coding.Why24AppendixANF
