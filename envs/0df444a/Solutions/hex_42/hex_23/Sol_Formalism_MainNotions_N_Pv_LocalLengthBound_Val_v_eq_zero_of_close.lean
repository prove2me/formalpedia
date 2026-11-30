-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.Val.v_eq_zero_of_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:13:29.438291+00:00
-- url     : https://prove2.me/submissions/75490129-8124-4cb7-8990-afa2ebf32bb4

import Mathlib
import Definitions.hex_85.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ZpowNeOneOfClose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Val
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
private theorem withTop_zero_lt_one : (0 : WithTop ℚ) < 1 := by
  first
  | exact WithTop.coe_lt_coe.2 zero_lt_one
  | (rw [← WithTop.coe_zero, ← WithTop.coe_one, WithTop.coe_lt_coe]; norm_num)
  | norm_num
  | simp
variable {p : ℕ} (hp : p.Prime) (hv : v (p : LL) = 1)
include hp hv
end Formalism.MainNotions.N.Pv.LocalLengthBound.Val
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Val
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
variable {p : ℕ} (hp : p.Prime) (hv : v (p : LL) = 1)
include hp hv
omit hp hv
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Val
theorem _root_.solution {ξ : LL} (h1 : (1 : WithTop ℚ) ≤ v (ξ - 1)) : v ξ = 0 := by
  have hpos : 0 < v (ξ - 1) := lt_of_lt_of_le withTop_zero_lt_one h1
  have h0 : (0 : WithTop ℚ) ≤ v ((ξ - 1) + 1) := v.map_le_add hpos.le v.map_one.symm.le
  rw [sub_add_cancel] at h0
  refine le_antisymm (not_lt.mp fun hlt => ?_) h0
  have h3 : min (v ξ) (v (ξ - 1)) ≤ v (ξ + -(ξ - 1)) :=
    v.map_le_add (min_le_left _ _) (by rw [v.map_neg]; exact min_le_right _ _)
  have e : ξ + -(ξ - 1) = 1 := by ring
  rw [e, v.map_one] at h3
  exact absurd h3 (not_le.mpr (lt_min hlt hpos))
end Formalism.MainNotions.N.Pv.LocalLengthBound.Val
