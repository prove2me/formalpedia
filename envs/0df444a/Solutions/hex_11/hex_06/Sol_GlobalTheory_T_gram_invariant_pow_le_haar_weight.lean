-- Prove2me | solution 1 for GlobalTheory.T.gram_invariant_pow_le_haar_weight
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:10:27.374489+00:00
-- url     : https://prove2.me/submissions/524a4ace-0616-40f4-8b90-2166c70d32a5

import Mathlib
import Definitions.hex_41.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramInvariantPowLeHaarWeight
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_1b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramInvariantPowLeHaarWeightStatement
import Theorems.hex_27.hex_76.Thm_GlobalTheory_HaarWeight_gram_pow_le_haar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (r k TT : ℕ) (rd H : ℝ) (γ : PN.Pts E r), 0 < rd → (∀ a, 1 ≤ ∏ v : InfinitePlace E, (rd ^ (2 * (endIdx γ a * (2 * r + 1 - endIdx γ a))))⁻¹ * v (endMin γ a) ^ 2) → NDPt rd γ ≤ H → NGPt rd TT γ ^ (k - 1) ≤ H ^ (6 * (2 * r + 2)) * nPt rd k TT γ := by
  first | exact @GlobalTheory.HaarWeight.gram_pow_le_haar | exact GlobalTheory.HaarWeight.gram_pow_le_haar | (intros; apply GlobalTheory.HaarWeight.gram_pow_le_haar <;> assumption)
