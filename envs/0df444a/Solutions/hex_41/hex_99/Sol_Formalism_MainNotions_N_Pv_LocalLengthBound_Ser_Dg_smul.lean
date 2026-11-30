-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.Dg_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:48:04.272814+00:00
-- url     : https://prove2.me/submissions/61b521f7-c8f7-4ec6-a37a-5fbabfa1dd03

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
theorem _root_.solution {Fil : ℤ → Submodule LL V} {s : ℤ} {f : ℤ → V} (h : Dg Fil s f) (c : LL) :
    Dg Fil s (c • f) := by
  intro k
  rw [Pi.smul_apply]
  exact Submodule.smul_mem _ c (h k)
end Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
