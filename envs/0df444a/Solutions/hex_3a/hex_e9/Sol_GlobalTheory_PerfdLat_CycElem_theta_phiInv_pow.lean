-- Prove2me | solution 1 for GlobalTheory.PerfdLat.CycElem.theta_phiInv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:03:03.762635+00:00
-- url     : https://prove2.me/submissions/6c832605-0c5a-457d-b236-dd171c37b721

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
theorem _root_.solution (a : Ainf p S.R) :
    Ideal.Quotient.mk (Ideal.span {(p : S.R)}) (fontaineTheta S.R p (phiInv p S.R a)) ^ p =
      Ideal.Quotient.mk _ (fontaineTheta S.R p a) := by
  have h : phiInv p S.R a ^ p - a ∈ Ideal.span {(p : Ainf p S.R)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub, map_pow, sub_eq_zero]
    conv_rhs => rw [← Dieudonne.frobenius_phiInv a]
    rw [constantCoeff_apply, constantCoeff_apply, coeff_frobenius_charP]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub, ← hc, map_mul, map_natCast]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
end GlobalTheory.PerfdLat.CycElem
