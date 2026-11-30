-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.cupL_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:49.675732+00:00
-- url     : https://prove2.me/submissions/0430620a-7dbf-4a3c-9d8c-49d5de9572df

import Mathlib
import Definitions.hex_8f.hex_f9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_HeqOfEqCast
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall
import Definitions.hex_58.hex_33.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupLZeroRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable (l : ℕ) [Fact l.Prime]
variable {E : Spc} {n m i j n' i' : ℤ} (hI : ZIn) (h1 : n + m = n') (h2 : i + j = i')
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution (x : Hl l E n i) : cupL l hI h1 h2 x (0 : Hl l E m j) = 0 := by
  apply Subtype.ext
  funext k
  change (cup _ _ 0).cast h1 h2 = 0
  rw [map_zero, cast_zero]
end CrystallineSemistableComparison.AdicCoh
