-- Prove2me | solution 1 for PositivityTheory.RgJS.jacobi_trudi_padding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:50:57.156151+00:00
-- url     : https://prove2.me/submissions/d49de4b2-1e8c-4d25-b253-d204ea7fc9bb

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_82.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_JacobiTrudiPadding_JacobiTrudiPadding
import Theorems.hex_6a.hex_1c.Thm_PositivityTheory_RgJS_JacobiTrudiPadding_jt_pad_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix
open PositivityTheory PositivityTheory.RgJS
namespace PositivityTheory.RgJS
theorem _root_.solution : JTPad := by
  intro m m' hm α l
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact JacobiTrudiPadding.jt_pad_add m' d α l
end PositivityTheory.RgJS
