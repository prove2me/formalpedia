-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_first_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:36:45.844218+00:00
-- url     : https://prove2.me/submissions/6370eab9-89dc-4f2c-890c-0b31560369b1

import Definitions.hex_70.hex_47.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part00
import Definitions.hex_0e.hex_d1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part01
import Definitions.hex_7d.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part02
import Definitions.hex_9c.hex_24.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part03
import Definitions.hex_52.hex_37.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part04
import Definitions.hex_f3.hex_fd.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part05
import Definitions.hex_a9.hex_09.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part06
import Definitions.hex_ea.hex_15.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part07
import Definitions.hex_be.hex_38.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part08
import Definitions.hex_c9.hex_ec.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part09
import Definitions.hex_99.hex_8e.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part10
import Definitions.hex_ff.hex_bb.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part11
import Definitions.hex_0e.hex_dc.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part12
import Definitions.hex_d0.hex_84.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part13
import Definitions.hex_18.hex_e3.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part14
import Definitions.hex_ec.hex_8b.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part15
import Definitions.hex_da.hex_65.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Certificate
import Theorems.hex_d1.hex_cc.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_3
import Theorems.hex_0c.hex_15.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_4
import Theorems.hex_72.hex_bb.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_5
import Theorems.hex_31.hex_ff.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_6
import Theorems.hex_c7.hex_82.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_7
import Theorems.hex_5f.hex_49.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_8


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution (second third : Fin 10)
    (hfirst : (2 : Fin 10) < second) (hsecond : second < third) :
    sourceTripleCoefficient 2 second third = cubicGateCoefficient 2 second third := by
  fin_cases second
  · change (2 : Nat) < 0 at hfirst
    omega
  · change (2 : Nat) < 1 at hfirst
    omega
  · change (2 : Nat) < 2 at hfirst
    omega
  · exact sourceCoefficient_triple_2_3 third hsecond
  · exact sourceCoefficient_triple_2_4 third hsecond
  · exact sourceCoefficient_triple_2_5 third hsecond
  · exact sourceCoefficient_triple_2_6 third hsecond
  · exact sourceCoefficient_triple_2_7 third hsecond
  · exact sourceCoefficient_triple_2_8 third hsecond
  · change (9 : Nat) < third.val at hsecond
    omega
end QEC.Coding.Why24AppendixANF
