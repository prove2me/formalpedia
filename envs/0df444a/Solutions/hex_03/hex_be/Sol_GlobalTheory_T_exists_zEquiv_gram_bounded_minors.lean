-- Prove2me | solution 1 for GlobalTheory.T.exists_zEquiv_gram_bounded_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:14:11.330895+00:00
-- url     : https://prove2.me/submissions/c82cdf84-26c5-43a0-8397-509f64733cb5

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinors
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_a3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringOHolds
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Theorems.hex_5e.hex_bb.Thm_GlobalTheory_ReducedGram_exists_reduced


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], (∀ w : InfinitePlace K, w.IsComplex) → ∀ (r : ℕ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (p : Point K (r + 1)), IsInCell (ZhatOM Z) p → ∃ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) K, ZEquiv Z Z₂ ∧ ∀ (τ : K →+* ℂ) (t : ℕ) (I J : Fin t → Fin (r + 1)), ‖τ (Z₂.submatrix I J).det‖ ≤ 4 ^ (r + 1) * (((r + 1).factorial : ℕ) : ℝ) ^ 2 * (Real.sqrt (finrank ℚ K) * |(discr K : ℝ)| ^ (1 / (finrank ℚ K : ℝ))) ^ (2 * (r + 1)) * ∏ l ∈ Finset.Icc 1 (r + 1), (max 1 ‖τ (leadMinorE Z l)‖ * max 1 ‖τ (leadMinorE Z l)‖⁻¹) := by
  first | exact @GlobalTheory.ReducedGram.exists_reduced | exact GlobalTheory.ReducedGram.exists_reduced | (intros; apply GlobalTheory.ReducedGram.exists_reduced <;> assumption)
end _root_.GlobalTheory.T
