-- Prove2me | Definitions.hex_e7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylRepInvMulDiag
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylRepInvMulDiag
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:21:22.771158+00:00
-- url     : https://prove2.me/theorems/e7a5533b-e0ac-506b-88df-ef7e956c378c
-- title:
--   Weyl Rep Inv Mul Diag
-- statement:
--   Definitions and structural lemmas for Weyl Rep Inv Mul Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylRepInvMulDiag.lean

import Mathlib
import Definitions.hex_40.hex_ac.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GindikinKarpelevich_b751f5ace510dcb8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.WeylCell
namespace GlobalTheory.GKFactor
variable {k : Type} [Field k] {n : ℕ}
local notation "M" x:max => ((x : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)
end GlobalTheory.GKFactor


