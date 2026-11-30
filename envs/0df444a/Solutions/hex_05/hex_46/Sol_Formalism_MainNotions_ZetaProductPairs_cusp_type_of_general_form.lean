-- Prove2me | solution 1 for Formalism.MainNotions.ZetaProductPairs.cusp_type_of_general_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:48:00.189434+00:00
-- url     : https://prove2.me/submissions/dde3d13d-e574-4721-a68d-755f3f398be8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Theorems.hex_b8.hex_4e.Thm_Formalism_MainNotions_ZetaProductPairs_InChain_isTypeDv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaProductPairs
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : ThetaX D}
namespace Formalism.MainNotions.ZetaProductPairs
theorem _root_.solution (T : ThetaX D) (h : CuspTypeGeneralForm T) : ThetaCuspidalChain T := by
  intro hW
  obtain ⟨h1, h2⟩ := h hW
  exact ⟨fun μ j hj Φ F hF hc => h1 μ j hj Φ F (InChain.isTypeDv h1 hF F.2) hc, h2⟩
end Formalism.MainNotions.ZetaProductPairs
