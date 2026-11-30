-- Prove2me | solution 1 for QEC.Distillation.HH18.HH18SublogarithmicEntropy.p0EntropyGap_gt_thousandth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T21:40:13.741518+00:00
-- url     : https://prove2.me/submissions/3f3a3980-5b80-4175-ab9b-ab3742bb4ba9

import Definitions.hex_53.hex_96.Def_QEC_Distillation_LowOverheadProtocol_Sublogarithmic_BinomialTailAsymptotics
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_89.hex_68.Def_QEC_Distillation_LowOverheadProtocol_Sublogarithmic_Entropy
import Theorems.hex_45.hex_50.Thm_QEC_Distillation_HH18_HH18SublogarithmicEntropy_p0_log2_upper
import Theorems.hex_86.hex_bd.Thm_QEC_Distillation_HH18_HH18SublogarithmicEntropy_p0_logA_upper
import Theorems.hex_b1.hex_7b.Thm_QEC_Distillation_HH18_HH18SublogarithmicEntropy_p0_logB_lower
import Theorems.hex_c2.hex_c0.Thm_QEC_Distillation_HH18_HH18SublogarithmicEntropy_p0_logC_lower
import Theorems.hex_d6.hex_9d.Thm_QEC_Distillation_HH18_HH18SublogarithmicEntropy_p0_logD_lower
import Theorems.hex_25.hex_ed.Thm_QEC_Distillation_HH18_HH18SublogarithmicEntropy_p0CertifiedGapQ_gt_thousandth
import Theorems.hex_db.hex_2e.Thm_QEC_Distillation_HH18_HH18SublogarithmicEntropy_p0LinearLower_eq_gap
import Theorems.hex_51.hex_5c.Thm_QEC_Distillation_HH18_HH18SublogarithmicEntropy_p0_entropyGap_linear_form
import Theorems.hex_d0.hex_82.Thm_QEC_Distillation_EncodedCode_ImplementsLogicalGate_symm


set_option autoImplicit false
open scoped BigOperators
open QEC QEC.Distillation QEC.Distillation.HH18 QEC.Distillation.HH18.HH18SublogarithmicEntropy
open Filter Topology
noncomputable section
namespace QEC.Distillation.HH18.HH18SublogarithmicEntropy
theorem _root_.solution : (1 / 1000 : ℝ) < p0EntropyGap := by
  have hlinear : p0LinearLower ≤ p0EntropyGap := by
    rw [p0_entropyGap_linear_form]
    unfold p0LinearLower
    nlinarith [p0_log2_upper, p0_logA_upper, p0_logB_lower,
      p0_logC_lower, p0_logD_lower]
  calc
    (1 / 1000 : ℝ) < (p0CertifiedGapQ : ℝ) := by
      calc
        (1 / 1000 : ℝ) = ((1 / 1000 : ℚ) : ℝ) := by norm_num [Rat.cast_div]
        _ < (p0CertifiedGapQ : ℝ) := by
          exact_mod_cast p0CertifiedGapQ_gt_thousandth
    _ = p0LinearLower := p0LinearLower_eq_gap.symm
    _ ≤ p0EntropyGap := hlinear
end QEC.Distillation.HH18.HH18SublogarithmicEntropy
