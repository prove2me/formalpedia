-- Prove2me | Definitions.hex_b7.hex_2e.Def_Development_AutomorphicArithmetic_CharacterBoxes_EveryCharacter
-- name    : Development_AutomorphicArithmetic_CharacterBoxes_EveryCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:49:09.60278+00:00
-- url     : https://prove2.me/theorems/b72e5b10-4cc1-5a98-b809-29b525559d84
-- title:
--   Every Character
-- statement:
--   Definitions and structural lemmas for Every Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/EveryCharacter.lean

import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ShapeOf
import Definitions.hex_c5.hex_92.Def_Development_AutomorphicArithmetic_CharacterBoxes_ShapeWin
import Definitions.hex_1f.hex_c9.Def_Development_AutomorphicArithmetic_CharacterBoxes_SupplyChi
import Definitions.hex_eb.hex_bf.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imprimitive
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc
def UpperTheory.EveryCharacter : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0


