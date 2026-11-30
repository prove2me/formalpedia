-- Prove2me | Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T03:48:06.942847+00:00
-- url     : https://prove2.me/theorems/81a83d92-78f5-40b8-9f65-13136ada683d
-- title:
--   Exists Col Reduced
-- statement:
--   Definitions and structural lemmas for Exists Col Reduced, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColReduced.lean

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
namespace GlobalTheory.FinGL.Bruhat
variable {F : Type} [Field F] {n : ℕ}
def mono (m : Equiv.Perm (Fin n) × (Fin n → Fˣ)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun a c => if a = m.1 c then (m.2 c : F) else 0
end GlobalTheory.FinGL.Bruhat


