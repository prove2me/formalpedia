-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.Val.zpow_ne_one_of_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:47:21.876436+00:00
-- url     : https://prove2.me/submissions/e7dfbfd0-a850-41dc-8c07-2efa8fea1db9

import Mathlib
import Definitions.hex_85.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ZpowNeOneOfClose
import Theorems.hex_53.hex_86.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Val_pow_ne_one_of_close

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Val
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
variable {p : ℕ} (hp : p.Prime) (hv : v (p : LL) = 1)
include hp hv
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Val
theorem _root_.solution (hp3 : 3 ≤ p) (ξ : LL) (h1 : (1 : WithTop ℚ) ≤ v (ξ - 1))
    (hne : ξ ≠ 1) (k : ℤ) (hk : k ≠ 0) : ξ ^ k ≠ 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have hn : 0 < n := by omega
    rw [zpow_natCast]
    exact pow_ne_one_of_close v hp hv hp3 n ξ hn h1 hne
  · have hn : 0 < n := by omega
    rw [zpow_neg, zpow_natCast, Ne, inv_eq_one]
    exact pow_ne_one_of_close v hp hv hp3 n ξ hn h1 hne
end Formalism.MainNotions.N.Pv.LocalLengthBound.Val
