-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.decomposition_of_three_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:22:59.97986+00:00
-- url     : https://prove2.me/submissions/fe428ec8-dec2-4dc3-b329-cf3e949e3eb4

import Definitions.hex_9c.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecIdentity
import Definitions.hex_f9.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ProjectionMemPartialSpan
import Definitions.hex_ff.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ImportsAlt
import Definitions.hex_37.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembAlgF
import Definitions.hex_fc.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDegF
import Definitions.hex_55.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembLabF
import Definitions.hex_86.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembershipOfThreeParts
import Theorems.hex_7d.hex_8b.Thm_Formalism_MainNotions_Proposition5Numerics_atl
import Theorems.hex_85.hex_d2.Thm_Formalism_MainNotions_Proposition5Numerics_restDecG_of
import Theorems.hex_5d.hex_4c.Thm_Formalism_MainNotions_Proposition5Numerics_valComp
import Theorems.hex_26.hex_f9.Thm_Formalism_MainNotions_Proposition5Numerics_valSlice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hVB : RestValBdG) (hXX : RestXXG) (hDd : RestDdG) : RestDecG :=
  restDecG_of atl valSlice valComp hVB hXX hDd
end Formalism.MainNotions.Proposition5Numerics
