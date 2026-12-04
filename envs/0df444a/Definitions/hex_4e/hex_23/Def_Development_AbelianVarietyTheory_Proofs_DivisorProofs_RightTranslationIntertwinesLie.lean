-- Prove2me | Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:56:27.644024+00:00
-- url     : https://prove2.me/theorems/4e23b37a-fbdb-58fa-b7ae-264c79f49d0e
-- title:
--   Right Translation Intertwines Lie
-- statement:
--   Definitions and structural lemmas for Right Translation Intertwines Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightTranslationIntertwinesLie.lean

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
namespace GlobalTheory.TorFin.RightTr
variable {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
end GlobalTheory.TorFin.RightTr


