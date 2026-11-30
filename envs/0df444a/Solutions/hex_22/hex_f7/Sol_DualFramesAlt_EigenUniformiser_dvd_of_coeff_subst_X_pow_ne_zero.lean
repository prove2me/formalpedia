-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.dvd_of_coeff_subst_X_pow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:38.548786+00:00
-- url     : https://prove2.me/submissions/3b34e3de-d859-4a48-b48e-825b82ceb4a6

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
section Coordinate
variable {p : PowerSeries O} (hp0 : constantCoeff p = 0) (hp1 : IsUnit (coeff 1 p))
include hp0 hp1
end Coordinate
private theorem coeff_subst_X_pow_eq_ite_dvd {s : ℕ} (hs : s ≠ 0) (h : PowerSeries O) (k : ℕ) :
    coeff k (PowerSeries.subst (X ^ s : PowerSeries O) h) = if s ∣ k then coeff (k / s) h else 0 := by
  rw [coeff_subst' (R := O) (HasSubst.X_pow (R := O) hs)]
  by_cases hk : s ∣ k
  · obtain ⟨m, rfl⟩ := hk
    rw [finsum_eq_single _ m]
    · try beta_reduce
      rw [if_pos (dvd_mul_right s m), Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hs), ← pow_mul]
      simp [coeff_X_pow]
    · intro d hd
      try beta_reduce
      rw [← pow_mul, coeff_X_pow, if_neg, smul_zero]
      intro h'
      exact hd (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs) h').symm
  · rw [if_neg hk, finsum_eq_single _ 0]
    · try beta_reduce
      rw [pow_zero, coeff_one, if_neg, smul_zero]
      rintro rfl
      exact hk (dvd_zero s)
    · intro d _
      try beta_reduce
      rw [← pow_mul, coeff_X_pow, if_neg, smul_zero]
      rintro rfl
      exact hk (dvd_mul_right s d)
end DualFramesAlt.EigenUniformiser
end

set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution {s : ℕ} (hs : s ≠ 0) (h : PowerSeries O) (k : ℕ)
    (hk : coeff k (PowerSeries.subst (X ^ s : PowerSeries O) h) ≠ 0) : s ∣ k := by
  rw [coeff_subst_X_pow_eq_ite_dvd hs] at hk
  by_contra hn
  exact hk (if_neg hn)
end DualFramesAlt.EigenUniformiser
