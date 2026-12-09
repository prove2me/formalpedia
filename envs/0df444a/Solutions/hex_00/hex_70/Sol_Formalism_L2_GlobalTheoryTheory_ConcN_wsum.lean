-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.wsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:41:09.830677+00:00
-- url     : https://prove2.me/submissions/d2840de4-cfcb-4d8f-b6e4-6c8140c10413

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_7d.hex_0b.Thm_Formalism_CyclotomicNorms_CycleTypeFiniteOrder_t1
import Theorems.hex_9a.hex_f5.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_Model_h6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution (t1 t2 t34 t5 t6 : ℝ) (P eu X3 : ℝ) (hP1 : 1 ≤ P) (heu : 0 ≤ eu) (hX : 103 ≤ X3)
    (h1 : t1 ≤ 3 * P * eu) (h2 : t2 ≤ 92 * P * eu) (h34 : t34 ≤ 2 * (P * P) * (eu + 2 * P * eu))
    (h5 : t5 ≤ P * eu) (h6 : t6 ≤ eu) : t1 + t2 + t34 + t5 + t6 ≤ P ^ 3 * X3 * eu := by
  have hP0 : 0 ≤ P := le_trans zero_le_one hP1
  have hPP : 1 ≤ P * P := by nlinarith
  have hP3 : P ^ 3 = P * P * P := by ring
  have a1 : P * eu ≤ P ^ 3 * eu := by
    rw [hP3]; exact mul_le_mul_of_nonneg_right (by nlinarith) heu
  have a2 : P * P * eu ≤ P ^ 3 * eu := by
    rw [hP3]; exact mul_le_mul_of_nonneg_right (by nlinarith) heu
  have a3 : eu ≤ P ^ 3 * eu := by
    rw [hP3]; nlinarith [mul_nonneg (mul_nonneg hP0 hP0) heu]
  have a4 : P ^ 3 * 103 * eu ≤ P ^ 3 * X3 * eu := by
    have h0 : 0 ≤ P ^ 3 * eu := mul_nonneg (pow_nonneg hP0 3) heu
    nlinarith [h0]
  have e1 : 2 * (P * P) * (eu + 2 * P * eu) = 2 * (P * P * eu) + 4 * (P ^ 3 * eu) := by ring
  nlinarith [a1, a2, a3, a4, e1]
end Formalism.L2.GlobalTheoryTheory.ConcN
