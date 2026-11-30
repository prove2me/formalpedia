-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.hP_ne_zero_of_cand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:27:18.796144+00:00
-- url     : https://prove2.me/submissions/a78fb123-f4e3-4944-abd6-abfdb104e378

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (K : Consts) (p : ℕ) (hc : Cand D L K p) : hP D p ≠ 0 := by
  intro h0
  have h1 := hc.2.2.2.1
  rw [h0, addOrderOf_zero] at h1
  have he : 0 < L.sc.eps / 4 := div_pos L.sc.eps_pos (by norm_num)
  have h2 : 1 < L.sc.x ^ (L.sc.eps / 4) := Real.one_lt_rpow L.sc.one_lt_alt he
  push_cast at h1
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
