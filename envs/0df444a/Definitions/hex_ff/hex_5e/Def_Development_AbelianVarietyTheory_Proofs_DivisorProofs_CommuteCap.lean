-- Prove2me | Definitions.hex_ff.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteCap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteCap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:54:36.740727+00:00
-- url     : https://prove2.me/theorems/ff5e8d63-c868-569b-a214-4d5d723f6e17
-- title:
--   Commute Cap
-- statement:
--   Definitions and structural lemmas for Commute Cap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteCap.lean

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CommutingCapOperators
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {a : ℕ}
end GlobalTheory.CommutingCapOperators
end


