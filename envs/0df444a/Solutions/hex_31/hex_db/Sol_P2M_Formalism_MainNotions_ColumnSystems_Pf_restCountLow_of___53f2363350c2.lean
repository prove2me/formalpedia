-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ColumnSystems_Pf_restCountLow_of___53f2363350c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:16:06.009371+00:00
-- url     : https://prove2.me/submissions/5b25a545-9f8c-4687-9ac3-74a182feb7ca

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Theorems.hex_da.hex_49.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_restCountLow_of__215ee3d4900f
import Theorems.hex_c7.hex_35.Thm_Formalism_MainNotions_ColumnSystems_Pf_restMatchLow_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hCD : ChainDimAt) (hT : RestTail) (hMU : RestMatchUp) (hK : KeptBlocksBeyondThreshold) : RestCountLow :=
  restCountLow_of' hCD hT hMU (restMatchLow_of hK)
end Formalism.MainNotions.ColumnSystems.Pf
