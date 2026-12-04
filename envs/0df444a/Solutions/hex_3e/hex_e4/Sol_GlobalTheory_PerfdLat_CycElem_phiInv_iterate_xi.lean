-- Prove2me | solution 1 for GlobalTheory.PerfdLat.CycElem.phiInv_iterate_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:30:26.193587+00:00
-- url     : https://prove2.me/submissions/185934bb-a8fc-48c6-b875-db9b1b944285

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.CycElem
variable {p : ℕ} [Fact p.Prime] (S : CycPerfd p)
namespace GlobalTheory.PerfdLat.CycElem
theorem _root_.solution (n : ℕ) : (phiInv p S.R)^[n] (xi S.ε) = xiN S n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, phiInv_xiN]
end GlobalTheory.PerfdLat.CycElem
