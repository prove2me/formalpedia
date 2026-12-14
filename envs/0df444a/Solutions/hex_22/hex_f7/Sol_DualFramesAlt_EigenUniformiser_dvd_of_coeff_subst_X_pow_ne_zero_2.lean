-- Prove2me | solution 2 for DualFramesAlt.EigenUniformiser.dvd_of_coeff_subst_X_pow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:29.634712+00:00
-- url     : https://prove2.me/submissions/51719b5b-7640-4a74-ae53-a0a02d73c88f

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
theorem solution {s : ℕ} (hs : s ≠ 0) (h : PowerSeries O) (k : ℕ)
    (hk : coeff k (PowerSeries.subst (X ^ s : PowerSeries O) h) ≠ 0) : s ∣ k := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
