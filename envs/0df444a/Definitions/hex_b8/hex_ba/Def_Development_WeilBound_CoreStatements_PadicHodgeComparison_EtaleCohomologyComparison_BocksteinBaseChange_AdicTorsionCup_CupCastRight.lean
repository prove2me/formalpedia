-- Prove2me | Definitions.hex_b8.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupCastRight
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupCastRight
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:16:37.272131+00:00
-- url     : https://prove2.me/theorems/b8bab12f-9236-547d-9c91-19a0a28182cf
-- title:
--   Cup Cast Right
-- statement:
--   Definitions and structural lemmas for Cup Cast Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/CupCastRight.lean

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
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
namespace CrystallineSemistableComparison.AdicCoh
section Cast
variable {q : ℕ} {E : Spc}
theorem cast_zero {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') : (0 : Ht q E n i).cast h1 h2 = 0 := by
  subst h1 h2; rfl
theorem cast_add {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') (x y : Ht q E n i) :
    (x + y).cast h1 h2 = x.cast h1 h2 + y.cast h1 h2 := by
  subst h1 h2; rfl
def castH {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') : Ht q E n i →+ Ht q E n' i' where
  toFun x := x.cast h1 h2
  map_zero' := cast_zero h1 h2
  map_add' := cast_add h1 h2
end Cast
variable (l : ℕ) [Fact l.Prime]
variable {l} {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (l)
end CrystallineSemistableComparison.AdicCoh


