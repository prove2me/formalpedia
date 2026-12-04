-- Prove2me | Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T18:32:51.71954+00:00
-- url     : https://prove2.me/theorems/624a0c6c-ab4f-58e3-8d1f-f2df52c33d6f
-- title:
--   Hom Eq Zero Of Is Conn Of Is Et
-- statement:
--   Definitions and structural lemmas for Hom Eq Zero Of Is Conn Of Is Et, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomEqZeroOfIsConnOfIsEt.lean

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_29.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowCharEqOfIsReducedFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
namespace GlobalTheory
namespace PDivGroup
variable {p : ℕ} {k : Type} [Field k]
variable [Fact p.Prime] [CharP k p] [PerfectRing k p]
end PDivGroup
end GlobalTheory


