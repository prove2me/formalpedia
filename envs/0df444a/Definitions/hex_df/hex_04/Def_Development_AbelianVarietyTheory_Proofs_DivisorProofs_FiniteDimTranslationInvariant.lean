-- Prove2me | Definitions.hex_df.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimTranslationInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimTranslationInvariant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:57:28.552945+00:00
-- url     : https://prove2.me/theorems/df04801e-eb58-5eaa-a23d-4c0fdcc26ef8
-- title:
--   Finite Dim Translation Invariant
-- statement:
--   Definitions and structural lemmas for Finite Dim Translation Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimTranslationInvariant.lean

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
namespace GlobalTheory.TransODE
open NormedSpace
end GlobalTheory.TransODE


