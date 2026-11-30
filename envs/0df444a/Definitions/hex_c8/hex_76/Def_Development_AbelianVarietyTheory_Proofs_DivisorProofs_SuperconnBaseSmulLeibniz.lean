-- Prove2me | Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibniz
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibniz
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:49:37.957503+00:00
-- url     : https://prove2.me/theorems/c876f1d8-c6fe-405f-9f40-e2ab285f4dd3
-- title:
--   Superconn Base Smul Leibniz
-- statement:
--   Definitions and structural lemmas for Superconn Base Smul Leibniz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnBaseSmulLeibniz.lean

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsionForm.Leibniz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g m : ℕ}
end GlobalTheory.TorsionForm.Leibniz


