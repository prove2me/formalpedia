-- Prove2me | solution 1 for GlobalTheory.T.acris_isAdicComplete_span_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:21.626832+00:00
-- url     : https://prove2.me/submissions/c5a34a1c-b225-4a44-bb5b-a88f5328d8e8

import Mathlib
import Definitions.hex_eb.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisIsAdicComplete
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_a5.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisIsAdicCompleteStatement
import Theorems.hex_0e.hex_48.Thm_GlobalTheory_CompanionTheory_ACrisAdic_acris_isAdicComplete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime], IsAdicComplete (Ideal.span {(l : Acris l)}) (Acris l) := by
  first | exact @GlobalTheory.CompanionTheory.ACrisAdic.acris_isAdicComplete | exact GlobalTheory.CompanionTheory.ACrisAdic.acris_isAdicComplete | (intros; apply GlobalTheory.CompanionTheory.ACrisAdic.acris_isAdicComplete <;> assumption)
end _root_.GlobalTheory.T
