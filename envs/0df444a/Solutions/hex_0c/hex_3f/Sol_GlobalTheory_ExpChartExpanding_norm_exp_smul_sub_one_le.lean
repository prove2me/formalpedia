-- Prove2me | solution 1 for GlobalTheory.ExpChartExpanding.norm_exp_smul_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:22:20.75428+00:00
-- url     : https://prove2.me/submissions/7f5ffd47-f24c-4441-a264-f666ecbcf92d

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Theorems.hex_78.hex_24.Thm_GlobalTheory_ExpChartExpanding_norm_exp_sub_one_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
namespace GlobalTheory.ExpChartExpanding
theorem _root_.solution {E : A} (hE : ‖E‖ ≤ 1) {s t : ℝ} (ht : t ∈ Set.Icc 0 s) :
    ‖NormedSpace.exp (t • E) - 1‖ ≤ Real.exp s - 1 := by
  refine (norm_exp_sub_one_le _).trans ?_
  have : ‖t • E‖ ≤ s := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2, norm_nonneg E]
  linarith [Real.exp_le_exp.2 this]
end GlobalTheory.ExpChartExpanding
