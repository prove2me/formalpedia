-- Prove2me | solution 1 for CrystallineSemistableComparison.D.incF_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:07:57.123173+00:00
-- url     : https://prove2.me/submissions/83753f62-2d62-4056-b91f-8368b5070144

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
import Theorems.hex_2a.hex_61.Thm_CrystallineSemistableComparison_D_fv_inj
import Theorems.hex_4c.hex_fd.Thm_CrystallineSemistableComparison_D_fv_incF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (A : PAlg l) (n r : ℕ) : Function.Injective (incF A n r) := fun z z' e => fv_inj (by
  have := congrArg (fv (l := l) (A := A) (n := n) (r := r)) e
  rwa [fv_incF, fv_incF] at this)
end CrystallineSemistableComparison.D
