-- Prove2me | Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftIntSpec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftIntSpec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:57:56.231064+00:00
-- url     : https://prove2.me/theorems/5c9da4e7-00fc-5c99-8dbb-ab630b53ef45
-- title:
--   Lift Int Spec
-- statement:
--   Definitions and structural lemmas for Lift Int Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftIntSpec.lean

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOne
import Theorems.hex_78.hex_4e.Thm_GlobalTheory_IntNormFinExt_mem_OL_iff_norm_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
namespace GlobalTheory.IntDescend
variable {l : ℕ} [Fact l.Prime] (LL : FinExt l)
def liftInt (x : PadicAlgCl l) (hx : x ∈ LL.1 ∧ ‖x‖ ≤ 1) : ↥(OL LL) :=
  ⟨⟨x, hx.1⟩, (GlobalTheory.IntNormFinExt.mem_OL_iff_norm_le_one l LL ⟨x, hx.1⟩).2 hx.2⟩
end GlobalTheory.IntDescend
namespace GlobalTheory.IntDescend
end GlobalTheory.IntDescend


