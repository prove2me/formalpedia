-- Prove2me | Definitions.hex_07.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_StepA
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_StepA
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T22:54:43.1601+00:00
-- url     : https://prove2.me/theorems/073f0ff7-0884-533a-8372-dafbf4baf85f
-- title:
--   Step A
-- statement:
--   Definitions and structural lemmas for Step A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/StepA.lean

import Definitions.hex_f4.hex_20.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_ProperGenMap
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Onto
open Pb HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
end CrystallineSemistableComparison.Onto
end


