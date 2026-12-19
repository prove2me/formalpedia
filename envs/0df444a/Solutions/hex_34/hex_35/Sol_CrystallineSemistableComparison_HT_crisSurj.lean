-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.crisSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:39:22.783992+00:00
-- url     : https://prove2.me/submissions/57667d97-70e2-4cbd-97d6-9c2399eb1761

import Mathlib
import Definitions.hex_71.hex_f5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ToYIsFirstChernIff
import Definitions.hex_2f.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_GaloisTTransform
import Definitions.hex_a4.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmoothQ
import Definitions.hex_c7.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_RedInEx
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_60.hex_69.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CrisSurj
import Theorems.hex_8b.hex_ab.Thm_CrystallineSemistableComparison_PAlg_isBase_base
import Theorems.hex_25.hex_db.Thm_CrystallineSemistableComparison_RL_base_acr
import Theorems.hex_ea.hex_fd.Thm_GlobalTheory_CompanionTheory_TensOne_isBase_base
import Theorems.hex_97.hex_30.Thm_period_ring_base_base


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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb Pb.Kap PAlg
variable (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
namespace CrystallineSemistableComparison.HT
theorem _root_.solution : CrisSurj l := fun n => ((RL.base_acr (base l) isBase_base).2 n).1
end CrystallineSemistableComparison.HT
