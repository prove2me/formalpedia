-- Prove2me | solution 1 for CrystallineSemistableComparison.D.fv_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:39:06.804743+00:00
-- url     : https://prove2.me/submissions/c3e68145-2949-40ee-bb96-1521355e44ba

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded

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
theorem _root_.solution {A : PAlg l} {n r : ℕ} {z z' : (FilF l n r).obj A} (e : fv z = fv z') : z = z' := Subtype.ext e
end CrystallineSemistableComparison.D
