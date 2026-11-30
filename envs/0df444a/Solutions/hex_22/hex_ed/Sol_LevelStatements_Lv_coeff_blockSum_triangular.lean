-- Prove2me | solution 1 for LevelStatements.Lv.coeff_blockSum_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:38:02.447164+00:00
-- url     : https://prove2.me/submissions/64b62295-8322-4a44-8a82-a8748714617e

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_4d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero
import Theorems.hex_c4.hex_c4.Thm_LevelStatements_Lv_blockSum_add
import Theorems.hex_c7.hex_80.Thm_LevelStatements_Lv_blockSplit_add
import Theorems.hex_21.hex_f5.Thm_LevelStatements_Lv_coeff_blockSum_eq_zero
import Theorems.hex_da.hex_1b.Thm_LevelStatements_Lv_coeff_blockSum_single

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
    (hX : ι X = w * X ^ m) (hm : 0 < m) (g : ℕ → O) (n : ℕ) :
    coeff n (powerSeriesBlockSum ι m (powerSeriesBlockSplit m g)) =
      coeff n (powerSeriesBlockSum ι m (powerSeriesBlockSplit m fun n' => if n' < n then g n' else 0)) +
        g n * constantCoeff w ^ (n / m) := by
  have hsplit : g = (fun n' => if n' < n then g n' else 0) + (fun n' => if n' = n then g n else 0)
      + (fun n' => if n < n' then g n' else 0) := by
    funext n'
    simp only [Pi.add_apply]
    rcases lt_trichotomy n' n with h | rfl | h
    · rw [if_pos h, if_neg h.ne, if_neg (not_lt.mpr h.le), add_zero, add_zero]
    · simp
    · rw [if_neg (not_lt.mpr h.le), if_neg h.ne', if_pos h, zero_add, zero_add]
  conv_lhs => rw [hsplit]
  rw [blockSplit_add, blockSplit_add, blockSum_add, blockSum_add, map_add, map_add,
    coeff_blockSum_single hX hm n (g n),
    coeff_blockSum_eq_zero hX hm (fun n' => if n < n' then g n' else 0) n
      (fun n' hn' => if_neg (not_lt.mpr hn')), add_zero]
end LevelStatements.Lv
