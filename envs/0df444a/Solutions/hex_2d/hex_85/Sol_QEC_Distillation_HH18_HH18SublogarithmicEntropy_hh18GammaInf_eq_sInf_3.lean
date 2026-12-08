-- Prove2me | solution 3 for QEC.Distillation.HH18.HH18SublogarithmicEntropy.hh18GammaInf_eq_sInf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:48.013356+00:00
-- url     : https://prove2.me/submissions/031827ef-aa14-4086-9bf9-3483160cd4bf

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sInf; first | rfl | ring | abel | norm_num | simp_all | grind)
