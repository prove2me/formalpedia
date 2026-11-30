-- Prove2me | solution 1 for P2M_Formalism_MainNotions_DIV_Proofs_HHParts_Sc_le__5d62ad65d5b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:04:33.124785+00:00
-- url     : https://prove2.me/submissions/69b2948f-a8ed-41fd-bdb3-da88dd687441

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_f3.hex_70.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_a_le
import Theorems.hex_d2.hex_0f.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_b__le_a_62edb3220a0a
import Theorems.hex_f4.hex_9d.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_w___le_9b8f2bfec4c6
import Theorems.hex_ce.hex_4f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_Sc_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (hN : SizeN L) (hK : SizeK L) (hDel : SizeDel L) : L.Sc ≤ szPol L * L.sc.b :=
  (Sc_le hK hDel).trans ((w''_le hN).trans ((b'_le_a L).trans (a_le L hK)))
end Formalism.MainNotions.DIV.Proofs.HHParts
