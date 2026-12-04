-- Prove2me | solution 1 for GlobalTheory.T.chamber_coefficient_product_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:11:29.779494+00:00
-- url     : https://prove2.me/submissions/915b7d39-0f89-49de-8291-e820c32818a8

import Mathlib
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientProductFormula
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_c0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientProductFormulaStatement
import Theorems.hex_dd.hex_a8.Thm_GlobalTheory_Chamber_SumSplit_volume_sum_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Chamber
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ExpFamilyIntegral → FamilyProduct → ∀ (k : ℕ) (𝔞 : Submodule ℝ (A0 k)), IsLevi 𝔞 → ∀ X Y W : Finset (SV k) → A0 k, IsOrth 𝔞 X → IsOrth 𝔞 Y → (∀ P ∈ parF 𝔞 ∅, W P = X P + Y P) → ((∫ H : aMQ 𝔞 ∅, gamM 𝔞 ∅ W H : ℝ) : ℂ) = cM 𝔞 ∅ (expFam W) 0 ∧ cM 𝔞 ∅ (expFam W) 0 = ∑ Q ∈ parF 𝔞 ∅, cM 𝔞 Q (expFam X) 0 * cP Q ∅ (expFam Y) 0 ∧ cP ∅ ∅ (expFam Y) 0 = 1 := by
  first | exact @GlobalTheory.Chamber.SumSplit.volume_sum_split | exact GlobalTheory.Chamber.SumSplit.volume_sum_split | (intros; apply GlobalTheory.Chamber.SumSplit.volume_sum_split <;> assumption)
end _root_.GlobalTheory.T
