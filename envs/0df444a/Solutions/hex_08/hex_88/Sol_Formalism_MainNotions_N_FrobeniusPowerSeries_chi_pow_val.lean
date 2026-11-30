-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.chi_pow_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:05:59.7627+00:00
-- url     : https://prove2.me/submissions/6c837448-32ca-49bd-80ab-971861285ecb

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
import Theorems.hex_33.hex_f8.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_zero_lt_one__0d6f370731b5
import Theorems.hex_06.hex_a1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_val_eq_zero_of_sub_one
import Theorems.hex_7c.hex_30.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_chi_pow_nat_val
import Theorems.hex_13.hex_b2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_zpow_val_zero
import Theorems.hex_e1.hex_26.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_ne_zero_of_val_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ)) (l : ℕ) [Fact l.Prime]
    (hl2 : l ≠ 2) (hvl : v (l : LL) = 1) (χ : LL) (hχ : v (χ - 1) = 1) (m : ℤ) (hm : m ≠ 0) :
    v (χ ^ m - 1) = ((1 + padicValInt l m : ℕ) : WithTop ℚ) := by
  have hl : l.Prime := Fact.out
  have hχ0 : v χ = 0 := LemGA.val_eq_zero_of_sub_one v (by rw [hχ]; exact LemGA.zero_lt_one')
  have hne : χ ≠ 0 := LemGA.ne_zero_of_val_zero v hχ0
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have hn : n ≠ 0 := by rintro rfl; exact hm rfl
    rw [zpow_natCast, padicValInt.of_nat]
    exact LemGA.chi_pow_nat_val v l hl hl2 hvl χ hχ n hn
  · have hn : n ≠ 0 := by rintro rfl; exact hm (by simp)
    have hpv : padicValInt l (-(n : ℤ)) = padicValNat l n := by
      unfold padicValInt; rw [Int.natAbs_neg]; simp
    rw [hpv, zpow_neg, zpow_natCast]
    have hxn : v (χ ^ n) = 0 := by
      rw [AddValuation.map_pow, hχ0, smul_zero]
    have hinv : v ((χ ^ n)⁻¹) = 0 := by
      have := LemGA.zpow_val_zero v hχ0 hne (-(n : ℤ))
      rwa [zpow_neg, zpow_natCast] at this
    have e : (χ ^ n)⁻¹ - 1 = (χ ^ n)⁻¹ * -(χ ^ n - 1) := by
      rw [mul_neg, mul_sub, inv_mul_cancel₀ (pow_ne_zero n hne), mul_one]; ring
    rw [e, AddValuation.map_mul, AddValuation.map_neg, hinv, zero_add]
    exact LemGA.chi_pow_nat_val v l hl hl2 hvl χ hχ n hn
end Formalism.MainNotions.N.FrobeniusPowerSeries
