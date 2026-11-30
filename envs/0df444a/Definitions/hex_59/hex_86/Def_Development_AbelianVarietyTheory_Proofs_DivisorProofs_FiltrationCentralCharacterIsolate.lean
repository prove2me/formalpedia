-- Prove2me | Definitions.hex_59.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharacterIsolate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharacterIsolate
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:48:37.966947+00:00
-- url     : https://prove2.me/theorems/5986ade7-333e-4104-be86-335cd56cc273
-- title:
--   Filtration Central Character Isolate
-- statement:
--   Definitions and structural lemmas for Filtration Central Character Isolate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharacterIsolate.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
noncomputable section
namespace GlobalTheory
namespace CentralStepEigen
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end CentralStepEigen
end GlobalTheory


