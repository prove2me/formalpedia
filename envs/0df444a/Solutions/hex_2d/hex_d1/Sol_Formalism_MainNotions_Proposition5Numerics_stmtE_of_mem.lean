-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.stmtE_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:01:50.966517+00:00
-- url     : https://prove2.me/submissions/bc473363-7f28-44fe-bf93-2bc22616cae0

import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
import Definitions.hex_2e.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_GramExponentArithmetic
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Definitions.hex_c8.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembFinal
import Definitions.hex_c9.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport
import Theorems.hex_f6.hex_f3.Thm_Formalism_MainNotions_Proposition5Numerics_proposition5_holds
import Theorems.hex_21.hex_cf.Thm_Formalism_MainNotions_TestSideWords_stmtE_of_MP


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
open Formalism.MainNotions.TestSideWords
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hM : ∀ CLa Ck Crk Cdeg : ℝ, RestMEM D CLa Ck Crk Cdeg) : tableLineDegreeFive.ClosedFormOfAdmitted D :=
  stmtE_of_MP D hM fun CLa Ck Crk Cdeg => proposition5_holds D CLa Ck Crk Cdeg
end Formalism.MainNotions.Proposition5Numerics
