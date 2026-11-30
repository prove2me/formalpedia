-- Prove2me | solution 1 for DualFramesAlt.SatDVR.exists_toK_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:25:47.023917+00:00
-- url     : https://prove2.me/submissions/0efac988-f45a-40db-9005-db3be901c13a

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
import Theorems.hex_e2.hex_67.Thm_DualFramesAlt_SatDVR_toK_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR
variable {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}
namespace DualFramesAlt.SatDVR
theorem _root_.solution (y : Fin r → K) :
    ∃ d : O, d ≠ 0 ∧ ∃ x : Fin r → O, toK O K r x = algebraMap O K d • y := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) y
  choose x hx using hb
  refine ⟨b, nonZeroDivisors.ne_zero b.2, x, ?_⟩
  funext i
  rw [toK_apply, hx i, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
end DualFramesAlt.SatDVR
