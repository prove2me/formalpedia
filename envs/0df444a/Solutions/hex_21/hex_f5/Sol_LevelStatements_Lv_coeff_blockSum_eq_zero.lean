-- Prove2me | solution 1 for LevelStatements.Lv.coeff_blockSum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:05:47.260803+00:00
-- url     : https://prove2.me/submissions/cb013d1b-3f92-4170-ac50-8a80c787f9d6

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_4d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero
import Theorems.hex_b0.hex_5a.Thm_LevelStatements_Lv_X_pow_mul_dvd_algHom_of_X_pow_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries
variable {O : Type} [CommRing O]
namespace LevelStatements.Lv
theorem _root_.solution {ι : PowerSeries O →ₐ[O] PowerSeries O} {m : ℕ} {w : PowerSeries O}
    (hX : ι X = w * X ^ m) (hm : 0 < m) (h : ℕ → O) (n : ℕ) (hh : ∀ n' ≤ n, h n' = 0) :
    coeff n (powerSeriesBlockSum ι m (powerSeriesBlockSplit m h)) = 0 := by
  unfold powerSeriesBlockSum
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_X_pow_mul']
  split_ifs with hi
  · have hdiv : X ^ ((n - i) / m + 1) ∣ powerSeriesBlockSplit m h i := by
      rw [X_pow_dvd_iff]
      intro j hj
      simp only [powerSeriesBlockSplit, coeff_mk]
      apply hh
      have h1 : j ≤ (n - i) / m := by omega
      have h2 := Nat.mul_le_mul (le_refl m) h1
      have h3 := Nat.div_add_mod (n - i) m
      omega
    have hd := X_pow_mul_dvd_algHom_of_X_pow_dvd hX _ _ hdiv
    rw [X_pow_dvd_iff] at hd
    apply hd
    rw [Nat.mul_add, Nat.mul_one]
    have h3 := Nat.div_add_mod (n - i) m
    have h4 := Nat.mod_lt (n - i) hm
    omega
  · rfl
end LevelStatements.Lv
