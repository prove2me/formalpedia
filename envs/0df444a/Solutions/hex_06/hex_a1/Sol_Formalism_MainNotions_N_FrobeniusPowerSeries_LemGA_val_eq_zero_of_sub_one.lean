-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.val_eq_zero_of_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:23:49.982899+00:00
-- url     : https://prove2.me/submissions/846fbff7-66cd-4782-b69f-fa9f4caa1567

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub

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
open Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
variable {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
theorem _root_.solution {y : LL} (h : 0 < v (y - 1)) : v y = 0 := by
  have := AddValuation.map_eq_of_lt_sub v (show v (1 : LL) < v (y - 1) by rwa [AddValuation.map_one])
  rwa [AddValuation.map_one] at this
end Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
