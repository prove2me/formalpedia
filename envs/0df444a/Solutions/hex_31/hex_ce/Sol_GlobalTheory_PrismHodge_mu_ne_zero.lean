-- Prove2me | solution 1 for GlobalTheory.PrismHodge.mu_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:43:59.350138+00:00
-- url     : https://prove2.me/submissions/3d094e80-d607-4cf8-8183-82ba47bb4b05

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_a9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeAtOfPrismaticDieudonneAt
import Theorems.hex_ad.hex_7b.Thm_GlobalTheory_PrismHodge_theta_nu_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismHodge
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O] {ε : PreTilt O p}
namespace GlobalTheory.PrismHodge
theorem _root_.solution (hε : IsPrimitiveSystem ε) : Sandwich.mu ε ≠ 0 := fun h =>
  theta_nu_ne_zero hε (by rw [← phiInv_mu, h, map_zero, map_zero])
end GlobalTheory.PrismHodge
