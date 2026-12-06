-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.zA_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T17:47:05.105684+00:00
-- url     : https://prove2.me/submissions/ebee0b6b-b4f3-4ab2-a84a-8a68deedd84f

import Mathlib
import Definitions.hex_26.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_MulSubMulTo
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_bd.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_TowerSmulZero
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_0b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_H1LiftNaturality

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (σ : K.fixingSubgroup) (r : ℕ) :
    zA l ((DeRhamTwist.Twist.chi0 l σ.1 ^ r : ℤ_[l]ˣ) : ℤ_[l]) = χA (IntermediateField.fixingSubgroupEquiv K σ) ^ r := by
  rw [Units.val_pow_eq_pow_val, map_pow]
  rfl
end CrystallineSemistableComparison.HT
