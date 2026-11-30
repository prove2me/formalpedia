-- Prove2me | solution 1 for Formalism.MainNotions.DIV.La_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:11:25.919399+00:00
-- url     : https://prove2.me/submissions/141046d8-c175-4a73-bd3c-69a10671ecf9

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Theorems.hex_95.hex_35.Thm_Formalism_MainNotions_DIV_one_le_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.DIV
theorem _root_.solution (hS : SizeQD L) : 0 ≤ L.La := by
  unfold SizeData₂.La
  have h1 := one_le_a L
  have h2 : 1 ≤ D.host.rdE := hS.2.2.2.2.2.2.1
  exact Real.log_nonneg (by nlinarith)
end Formalism.MainNotions.DIV
