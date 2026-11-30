-- Prove2me | solution 1 for LevelStatements.Lv.eq_zero_of_blockSum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:51:04.49603+00:00
-- url     : https://prove2.me/submissions/42edcd25-792f-48d5-b5ad-f4330f2b5d4f

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_4d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero
import Theorems.hex_ec.hex_56.Thm_LevelStatements_Lv_blockSum_zero
import Theorems.hex_7f.hex_c3.Thm_LevelStatements_Lv_blockSplit_zero
import Theorems.hex_22.hex_ed.Thm_LevelStatements_Lv_coeff_blockSum_triangular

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
    (hX : ι X = w * X ^ m) (hm : 0 < m) (hw0 : IsUnit (constantCoeff w)) (g : ℕ → O)
    (h0 : powerSeriesBlockSum ι m (powerSeriesBlockSplit m g) = 0) (n : ℕ) : g n = 0 := by
  suffices H : ∀ N, ∀ k < N, g k = 0 from H (n + 1) n (Nat.lt_succ_self n)
  intro N
  induction N with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ N ih =>
    intro k hk
    by_cases hkN : k < N
    · exact ih k hkN
    · have hk' : k = N := by omega
      rw [hk']
      have h1 : (fun n' => if n' < N then g n' else 0) = (0 : ℕ → O) := by
        funext n'
        split_ifs with h
        · exact ih n' h
        · rfl
      have := coeff_blockSum_triangular hX hm g N
      rw [h0, h1, blockSplit_zero, blockSum_zero] at this
      simp only [map_zero, zero_add] at this
      exact ((hw0.pow (N / m)).mul_left_eq_zero).mp this.symm
end LevelStatements.Lv
