-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.obj_cayleyU_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:46:25.014152+00:00
-- url     : https://prove2.me/submissions/dde7fa6d-56a0-4a87-85d9-e282089cedb8

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Theorems.hex_58.hex_bd.Thm_Formalism_MainNotions_S_Inh_obj_cayleyU_of_card
import Theorems.hex_37.hex_1f.Thm_Formalism_MainNotions_S_Inh_obj_epsSH_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : Formalism.BasicNotions.D7) : ∃ P, IsCayleyU D.R.k D.R.rS (epsSH D.R) P :=
  obj_cayleyU_of_card _ _ _ (obj_epsSH_card D.R)
end Formalism.MainNotions.S.Inh
