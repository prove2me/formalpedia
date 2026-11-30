-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.cast_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:23:23.060128+00:00
-- url     : https://prove2.me/submissions/73dd8e51-8f56-4365-a2ce-c6f308c90113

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
theorem _root_.solution {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') {x y : Ht q E n i} : x.cast h1 h2 = y.cast h1 h2 ↔ x = y := by
  subst h1 h2; rfl
end CrystallineSemistableComparison.AdicCoh
