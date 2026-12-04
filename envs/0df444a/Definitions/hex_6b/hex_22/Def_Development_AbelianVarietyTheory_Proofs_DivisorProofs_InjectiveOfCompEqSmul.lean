-- Prove2me | Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:40:32.124544+00:00
-- url     : https://prove2.me/theorems/6b220703-bce8-54f4-a8a2-d9144b867ad7
-- title:
--   Injective Of Comp Eq Smul
-- statement:
--   Definitions and structural lemmas for Injective Of Comp Eq Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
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
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
namespace GlobalTheory.PerfdLat.HodgeTateBal
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p}
def lieVal (S : CycPerfd p) : S.R := D.toLie (PDivGroup.mu p S.R) (D.e S) (dlogT p S.R)
variable {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
end GlobalTheory.PerfdLat.HodgeTateBal
namespace GlobalTheory.PerfdLat
end GlobalTheory.PerfdLat


