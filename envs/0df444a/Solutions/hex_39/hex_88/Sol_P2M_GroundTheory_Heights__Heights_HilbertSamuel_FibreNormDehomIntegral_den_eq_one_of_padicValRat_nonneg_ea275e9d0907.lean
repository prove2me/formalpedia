-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomIntegral_den_eq_one_of_padicValRat_nonneg_ea275e9d0907
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:11.09963+00:00
-- url     : https://prove2.me/submissions/33c78d16-5dc1-4b1d-89b8-371102e44aec

import Mathlib
import Definitions.hex_56.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomIntegral
import Definitions.hex_3f.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormBadPrimesFinite
import Definitions.hex_76.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormGoodPrimeIntegral
import Definitions.hex_40.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPrimeBound
import Definitions.hex_fa.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormDehomIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomIntegral
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomIntegral
theorem _root_.solution {a : ℚ} (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p a) : a.den = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have := Fact.mk hp
  have hnum : ¬ (p : ℤ) ∣ a.num := by
    intro hn
    have h1 : p ∣ Nat.gcd a.num.natAbs a.den := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hn) hpd
    rw [a.reduced.gcd_eq_one] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have h0 := h p hp
  rw [padicValRat, padicValInt.eq_zero_of_not_dvd hnum] at h0
  have h2 : 1 ≤ padicValNat p a.den := one_le_padicValNat_of_dvd a.den_ne_zero hpd
  omega
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomIntegral
