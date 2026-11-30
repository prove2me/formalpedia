-- Prove2me | Definitions.hex_a0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueShuffle
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueShuffle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:08:18.273112+00:00
-- url     : https://prove2.me/theorems/a0c79aef-2cf8-4fbe-88ad-dfe78447eecd
-- title:
--   Exists Unique Shuffle
-- statement:
--   Definitions and structural lemmas for Exists Unique Shuffle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueShuffle.lean

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Formalism.L2.DIV GlobalTheory.FinGL.Bruhat
open scoped Classical
namespace GlobalTheory.GLm.Shuffle
variable {g : ℕ} [Fact g.Prime] {n : ℕ}
noncomputable def key (S : Fin n → Prop) (r : Fin n) : ℕ := if S r then (r : ℕ) else n + r
end GlobalTheory.GLm.Shuffle


