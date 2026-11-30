-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.cup_cast_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:24:07.636906+00:00
-- url     : https://prove2.me/submissions/0995e064-f632-41ef-a5ca-5250f9fd504a

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_b8.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupCastRight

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable {q : ℕ} {E : Spc}
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution {n m i j m' j' : ℤ} (h1 : m = m') (h2 : j = j') (x : Ht q E n i) (y : Ht q E m j) :
    cup q x (y.cast h1 h2) = (cup q x y).cast (by rw [h1]) (by rw [h2]) := by
  subst h1 h2; rfl
end CrystallineSemistableComparison.AdicCoh
