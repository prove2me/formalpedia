-- Prove2me | Definitions.hex_ac.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DualUnique
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_DualUnique
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:24.213131+00:00
-- url     : https://prove2.me/theorems/ac799b7d-b8eb-537f-b426-db89dd99cf26
-- title:
--   Dual Unique
-- statement:
--   Definitions and structural lemmas for Dual Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/DualUnique.lean

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_9b.hex_25.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Ga
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
section
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {N : ℕ}
end
end PositivityTheory.HtPt.Ga


