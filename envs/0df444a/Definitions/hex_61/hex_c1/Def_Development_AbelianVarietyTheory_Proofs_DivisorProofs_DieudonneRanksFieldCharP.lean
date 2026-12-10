-- Prove2me | Definitions.hex_61.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T05:50:07.421669+00:00
-- url     : https://prove2.me/theorems/61c14560-f973-53e0-b137-c9b7fcd1a571
-- title:
--   Dieudonne Ranks Field Char P
-- statement:
--   Definitions and structural lemmas for Dieudonne Ranks Field Char P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneRanksFieldCharP.lean

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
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
open CategoryTheory TensorProduct
namespace GlobalTheory
namespace PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime]
section BaseChange
variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S] {G H : PDivGroup p R}
end BaseChange
variable (hW : Published.BarsottiTateDieudonne.WittModule) {K : Type} [Field K] (h : (p : K) = 0)
include hW h
end PDivGroup
end GlobalTheory


