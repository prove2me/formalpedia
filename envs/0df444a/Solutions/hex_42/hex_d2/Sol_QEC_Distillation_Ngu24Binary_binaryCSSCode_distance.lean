-- Prove2me | solution 1 for QEC.Distillation.Ngu24Binary.binaryCSSCode_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-09T12:46:48.640168+00:00
-- url     : https://prove2.me/submissions/b71d9014-db3a-404f-a782-8a8cdc4a22eb

import Definitions.hex_8a.hex_f3.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryParameters
import Definitions.hex_61.hex_dc.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinarySelfDual
import Definitions.hex_20.hex_31.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryCubicBridge
import Definitions.hex_f6.hex_eb.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryTensorEncoding
import Definitions.hex_fc.hex_54.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryFamily
import Theorems.hex_8e.hex_95.Thm_QEC_Distillation_Ngu24Binary_binaryDistance_detects
import Theorems.hex_c1.hex_ab.Thm_QEC_Distillation_Ngu24Binary_binaryDistance_fails_succ
import Theorems.hex_90.hex_c5.Thm_QEC_Distillation_Ngu24Binary_binaryEncodedCode_code_eq_cssCode


set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Ngu24Binary
open Coding Semantics Ngu24MultiplicativeCSS
open Coding.AlgebraicGeometry.F256GarciaStichtenoth
open Filter
namespace QEC.Distillation.Ngu24Binary
theorem _root_.solution (i : Nat) :
    QuditSubsystem.BPTMeasurementDistance (binaryCSSCode i).stabilizer.code (binaryDistance i) ∧
      ¬ QuditSubsystem.BPTMeasurementDistance (binaryCSSCode i).stabilizer.code (binaryDistance i + 1) := by
  rw [← binaryEncodedCode_code_eq_cssCode]
  exact ⟨binaryDistance_detects i, binaryDistance_fails_succ i⟩
end QEC.Distillation.Ngu24Binary
