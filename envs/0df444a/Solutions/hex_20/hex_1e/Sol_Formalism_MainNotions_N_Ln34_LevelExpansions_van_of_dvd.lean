-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.van_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:14:28.435698+00:00
-- url     : https://prove2.me/submissions/42b8ad5d-16df-4d69-966c-b88888acc793

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution {y u G : PowerSeries LL} (hy : y = X * u) (N : ℕ) :
    ∀ i < N, coeff i (y ^ N * G) = 0 := by
  have hd : (X : PowerSeries LL) ^ N ∣ y ^ N * G := by
    rw [hy, mul_pow, mul_assoc]
    exact Dvd.intro _ rfl
  first
  | exact PowerSeries.X_pow_dvd_iff.mp hd
  | (intro i hi; rw [hy, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)])
end Formalism.MainNotions.N.Ln34.LevelExpansions
