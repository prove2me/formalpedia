-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.hP_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:41:30.745455+00:00
-- url     : https://prove2.me/submissions/5ccf6f83-721d-4237-aa01-806366062733

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Theorems.hex_d7.hex_58.Thm_Formalism_MainNotions_Inhab_hP_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {D D' : D7} (h : fieldData D = fieldData D') (p : ℕ) : (G.hP D p).val = (G.hP D' p).val := by
  rw [hP_val, hP_val, h]
end Formalism.MainNotions.Inhab
