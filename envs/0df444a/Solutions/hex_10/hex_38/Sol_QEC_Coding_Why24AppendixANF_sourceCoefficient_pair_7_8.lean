-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_7_8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T13:41:09.4673+00:00
-- url     : https://prove2.me/submissions/750ad4af-8738-4273-a1a5-12405f2dd751

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_8b.hex_b1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartD

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution :
    sourcePairCoefficient 7 8 = quadraticGateCoefficient 7 8 := by
  decide
end QEC.Coding.Why24AppendixANF
