-- Prove2me | Definitions.hex_da.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCentralizerComm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCentralizerComm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:45:22.561867+00:00
-- url     : https://prove2.me/theorems/da976119-57ea-53fe-90f5-ed32ff6eb7d0
-- title:
--   Base Change Centralizer Comm
-- statement:
--   Definitions and structural lemmas for Base Change Centralizer Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeCentralizerComm.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LKMid GlobalTheory.LKTrip GlobalTheory.LKRes
open scoped TensorProduct
namespace GlobalTheory.LKCentAf
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
end GlobalTheory.LKCentAf


