-- Prove2me | Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:28.783143+00:00
-- url     : https://prove2.me/theorems/21974332-3f23-5001-88ba-cebe526c22f3
-- title:
--   Flat Form Type One One
-- statement:
--   Definitions and structural lemmas for Flat Form Type One One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormTypeOneOne.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
namespace GlobalTheory.FlatTypeOneOne
section Family
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
end Family
end GlobalTheory.FlatTypeOneOne


