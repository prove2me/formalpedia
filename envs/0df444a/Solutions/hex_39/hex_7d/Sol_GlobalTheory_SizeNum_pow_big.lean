-- Prove2me | solution 1 for GlobalTheory.SizeNum.pow_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:17:57.972131+00:00
-- url     : https://prove2.me/submissions/a243cfc5-4ddb-43ba-989c-470d4493c0a4

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHyps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SizeNum
namespace GlobalTheory.SizeNum
theorem _root_.solution (n : ℝ) (hn : 1000 ≤ n) : 1000 * n ^ 5 ≤ n ^ 18 / 32 ∧ n ^ 3 ≤ n ^ 5 ∧ n ^ 2 ≤ n ^ 5 ∧
    n ^ 4 ≤ n ^ 5 ∧ 1 ≤ n ^ 5 ∧ n ^ 18 ≤ n ^ 19 := by
  have h1 : (1 : ℝ) ≤ n := by linarith
  have h5 : 0 ≤ n ^ 5 := by positivity
  have h13 : (32000 : ℝ) ≤ n ^ 13 := by
    calc (32000 : ℝ) ≤ 1000 ^ 13 := by norm_num
      _ ≤ n ^ 13 := by gcongr
  refine ⟨?_, pow_le_pow_right₀ h1 (by norm_num), pow_le_pow_right₀ h1 (by norm_num),
    pow_le_pow_right₀ h1 (by norm_num), one_le_pow₀ h1, pow_le_pow_right₀ h1 (by norm_num)⟩
  have e : n ^ 18 = n ^ 13 * n ^ 5 := by ring
  rw [e]
  nlinarith
end GlobalTheory.SizeNum
