-- Prove2me | Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:58:55.83063+00:00
-- url     : https://prove2.me/theorems/86b8a1d8-827f-5c19-95b2-f3ea864a90b8
-- title:
--   Exists Mul Add
-- statement:
--   Definitions and structural lemmas for Exists Mul Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulAdd.lean

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.RingChain GlobalTheory.PerfdLat GlobalTheory.RingChain.FrobLin Matrix
open scoped TensorProduct Pointwise
namespace GlobalTheory.RingChain.MatFrob
variable {A : Type} [CommRing A] {p : ℕ} {m r m₂ r₂ : ℕ}
def ent {B : Type} {a b : ℕ} (X : Matrix (Fin a) (Fin b) B) : Set B := Set.range fun z : Fin a × Fin b => X z.1 z.2
end GlobalTheory.RingChain.MatFrob
end


