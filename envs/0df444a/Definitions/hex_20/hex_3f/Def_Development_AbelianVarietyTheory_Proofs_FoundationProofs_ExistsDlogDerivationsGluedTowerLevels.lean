-- Prove2me | Definitions.hex_20.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsGluedTowerLevels
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsGluedTowerLevels
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:00:23.20551+00:00
-- url     : https://prove2.me/theorems/203f67ff-236d-4660-967c-2b0628b52698
-- title:
--   Exists Dlog Derivations Glued Tower Levels
-- statement:
--   Definitions and structural lemmas for Exists Dlog Derivations Glued Tower Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDlogDerivationsGluedTowerLevels.lean

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LevGlue
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
end GlobalTheory.LevGlue


