-- Prove2me | solution 1 for GlobalTheory.T.sum_absNorm_rpow_neg_le_dedekindZeta_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:17:36.845561+00:00
-- url     : https://prove2.me/submissions/92dbe2f0-f4d2-429d-83a1-d175a3e20c8a

import Mathlib
import Definitions.hex_08.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumAbsNormRpowNegLeDedekindZetaBound
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumAbsNormRpowNegLeDedekindZetaBoundStatement
import Theorems.hex_3b.hex_08.Thm_GlobalTheory_IdealZetaSum_sum_absNorm_rpow_neg_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Finset
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (s : ℝ), 1 < s → ∀ (S : Finset (Ideal (𝓞 K))), (∀ I ∈ S, I ≠ ⊥) → ∑ I ∈ S, (Ideal.absNorm I : ℝ) ^ (-s) ≤ (s / (s - 1)) ^ Module.finrank ℚ K := by
  first | exact @GlobalTheory.IdealZetaSum.sum_absNorm_rpow_neg_le | exact GlobalTheory.IdealZetaSum.sum_absNorm_rpow_neg_le | (intros; apply GlobalTheory.IdealZetaSum.sum_absNorm_rpow_neg_le <;> assumption)
end _root_.GlobalTheory.T
