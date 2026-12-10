-- Prove2me | Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFinite
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T08:25:51.175286+00:00
-- url     : https://prove2.me/theorems/e83ed89d-1c10-5bf2-9b75-01251f69af7d
-- title:
--   Dieudonne Modules Free Finite
-- statement:
--   Definitions and structural lemmas for Dieudonne Modules Free Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneModulesFreeFinite.lean

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
namespace GlobalTheory
namespace PDivGroup
variable {p : ℕ} {R : Type} [CommRing R]
variable [Fact p.Prime]
end PDivGroup
end GlobalTheory


