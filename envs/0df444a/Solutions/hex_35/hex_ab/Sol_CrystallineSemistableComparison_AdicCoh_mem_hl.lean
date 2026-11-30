-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.mem_hl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:23:28.219025+00:00
-- url     : https://prove2.me/submissions/7c4a0133-f59c-4792-951d-0663c7111f25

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
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution {E : Spc} {n i : ℤ} (x : ∀ k, HtL l k E n i) :
    x ∈ HlSub l E n i ↔ ∀ k, red (l ^ (k + 1)) (l ^ k) E n i (x (k + 1)) = x k := Iff.rfl
end CrystallineSemistableComparison.AdicCoh
