-- Prove2me | Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:39:08.669156+00:00
-- url     : https://prove2.me/theorems/8b1e2de9-58d6-570e-848c-bb219f82dd65
-- title:
--   Projective Range Of Comp Eq Smul
-- statement:
--   Definitions and structural lemmas for Projective Range Of Comp Eq Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRangeOfCompEqSmul.lean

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
open CategoryTheory WittVector TensorProduct
namespace GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
def thetaPhiInv (S : CycPerfd p) (n : ℕ) : Ainf p S.R →+* S.R := (fontaineTheta S.R p).comp (phiInv p S.R ^ n)
theorem thetaPhiInv_apply (S : CycPerfd p) (n : ℕ) (a : Ainf p S.R) :
    thetaPhiInv S n a = fontaineTheta S.R p ((phiInv p S.R)^[n] a) := by
  rw [thetaPhiInv, RingHom.comp_apply, RingHom.coe_pow]
instance thetaPhiInv_surjective (S : CycPerfd p) (n : ℕ) : RingHomSurjective (thetaPhiInv S n) :=
  ⟨fun x => by
    obtain ⟨a, rfl⟩ := S.surj x
    obtain ⟨b, rfl⟩ := (Function.RightInverse.surjective (Dieudonne.phiInv_frobenius (p := p) (O := S.R))).iterate n a
    exact ⟨b, thetaPhiInv_apply S n b⟩⟩
variable (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
end GlobalTheory.PerfdLat


