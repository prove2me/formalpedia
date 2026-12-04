-- Prove2me | solution 1 for Formalism.L2.DIV.vw_prime_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:30.73497+00:00
-- url     : https://prove2.me/submissions/e1c3cd67-834e-4362-a463-efe73e65ad37

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
import Theorems.hex_7d.hex_ed.Thm_P2M_Formalism_L2_DIV_plc_prime__50b5d15c899c
import Theorems.hex_04.hex_1c.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_int
import Theorems.hex_df.hex_69.Thm_Formalism_DivisionValues_W5_vw_int
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.L2.DIV
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime) (hne : p ≠ Formalism.EigenvalueLevelCeiling.plc w) :
    Formalism.DivisionValues.vw w (p : K) = 0 := by
  classical
  have hnot : (p : 𝓞 K) ∉ w.asIdeal := by
    intro hmem
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast] at hmem
    have hdvd : Formalism.EigenvalueLevelCeiling.plc w ∣ p := (ringChar.spec (𝓞 K ⧸ w.asIdeal) p).1 hmem
    exact hne ((Nat.prime_dvd_prime_iff_eq (plc_prime' w) hp).1 hdvd).symm
  have h : ((p : 𝓞 K) : K) = (p : K) := map_natCast _ p
  have hx : (p : 𝓞 K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hJ : (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K)) ≠ 0 := by
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hx
  rw [← h, Formalism.DivisionValues.W5.vw_int, FractionalIdeal.count_coe K w hJ]
  have hm : Associates.mk (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K)) ≠ 0 := by
    rwa [ne_eq, Associates.mk_eq_zero]
  have h0 : (Associates.mk w.asIdeal).count
      (Associates.mk (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K))).factors = 0 := by
    by_contra hc
    have h1 : 1 ≤ (Associates.mk w.asIdeal).count
        (Associates.mk (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K))).factors := Nat.one_le_iff_ne_zero.2 hc
    rw [← Associates.prime_pow_dvd_iff_le hm w.associates_irreducible, pow_one,
      Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at h1
    exact hnot h1
  rw [h0]
  rfl
end Formalism.L2.DIV
