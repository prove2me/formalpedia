-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ne_a_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:14:21.432421+00:00
-- url     : https://prove2.me/submissions/150dac74-cf9a-4018-9e16-ec2bdc880de9

import Definitions.hex_e6.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundLargePrimes
import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
import Theorems.hex_dd.hex_00.Thm_P2M_Formalism_BasicNotions_Scale_one_le_X__e65f810b33e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution : L.sc.a = L.sc.X' * L.sc.b' := by
  unfold Scale.b'
  have : L.sc.X' ≠ 0 := (lt_of_lt_of_le one_pos L.sc.one_le_X').ne'
  field_simp
end Formalism.MainNotions.FormalGroupSystem.Pf
