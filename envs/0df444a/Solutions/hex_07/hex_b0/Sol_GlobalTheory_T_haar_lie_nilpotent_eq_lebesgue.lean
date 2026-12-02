-- Prove2me | solution 1 for GlobalTheory.T.haar_lie_nilpotent_eq_lebesgue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:04:39.284082+00:00
-- url     : https://prove2.me/submissions/c7711f06-093e-4c9c-b9a4-7c02abe3e3c4

import Mathlib
import Definitions.hex_53.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgue
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
import Theorems.hex_bc.hex_cd.Thm_GlobalTheory_Amp_NLie_haarLie_eq_lebN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ k r : ℕ, haarLie (Nset k r) 1 = (2 ^ (r * (k + 1) + r * (r - 1)) : ℝ≥0∞) • lebN k r := by
  first | exact @GlobalTheory.Amp.NLie.haarLie_eq_lebN | exact GlobalTheory.Amp.NLie.haarLie_eq_lebN | (intros; apply GlobalTheory.Amp.NLie.haarLie_eq_lebN <;> assumption)
end _root_.GlobalTheory.T
