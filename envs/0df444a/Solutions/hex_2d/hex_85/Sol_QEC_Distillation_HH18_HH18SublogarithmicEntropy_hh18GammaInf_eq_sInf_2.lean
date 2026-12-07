-- Prove2me | solution 2 for QEC.Distillation.HH18.HH18SublogarithmicEntropy.hh18GammaInf_eq_sInf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:53.129953+00:00
-- url     : https://prove2.me/submissions/e4380140-4735-4b48-a4ce-c85caee16ce8

import Definitions.hex_53.hex_96.Def_QEC_Distillation_LowOverheadProtocol_Sublogarithmic_BinomialTailAsymptotics
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_89.hex_68.Def_QEC_Distillation_LowOverheadProtocol_Sublogarithmic_Entropy
set_option autoImplicit false
open scoped BigOperators
open QEC QEC.Distillation QEC.Distillation.HH18 QEC.Distillation.HH18.HH18SublogarithmicEntropy
open Filter Topology
noncomputable section
theorem solution : hh18GammaInf = sInf hh18GammaSet := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
