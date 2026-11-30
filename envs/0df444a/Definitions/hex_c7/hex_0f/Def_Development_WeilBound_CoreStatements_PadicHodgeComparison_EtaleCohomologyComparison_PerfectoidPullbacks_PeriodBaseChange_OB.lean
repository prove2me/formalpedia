-- Prove2me | Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:27.748353+00:00
-- url     : https://prove2.me/theorems/c70f9af2-d9e6-5149-adaf-c53880190112
-- title:
--   OB
-- statement:
--   Definitions and structural lemmas for OB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/PeriodBaseChange/OB.lean

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb
abbrev oT {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L)) : IdF (sP Q).A := stdI Q (some 0) 0
abbrev oB {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L)) : IdF (sP Q).A := stdI Q none 0
end CrystallineSemistableComparison.Pb


