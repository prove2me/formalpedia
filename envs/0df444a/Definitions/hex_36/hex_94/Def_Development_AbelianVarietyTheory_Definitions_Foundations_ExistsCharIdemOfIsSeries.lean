-- Prove2me | Definitions.hex_36.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharIdemOfIsSeries
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharIdemOfIsSeries
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T14:00:42.135409+00:00
-- url     : https://prove2.me/theorems/3694da9d-a35d-4478-bbb6-eacb87d9b11d
-- title:
--   Exists Char Idem Of Is Series
-- statement:
--   Definitions and structural lemmas for Exists Char Idem Of Is Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsCharIdemOfIsSeries.lean

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_fc.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharIdem
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical
namespace GlobalTheory.BadShare.Basic
section Central
variable {G : Type} [Group G] [Fintype G]
end Central
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
end GlobalTheory.BadShare.Basic


