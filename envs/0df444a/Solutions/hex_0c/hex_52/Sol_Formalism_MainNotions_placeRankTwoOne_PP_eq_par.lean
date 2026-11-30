-- Prove2me | solution 1 for Formalism.MainNotions.placeRankTwoOne.PP_eq_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:25:37.104612+00:00
-- url     : https://prove2.me/submissions/6e1d49dc-2712-41a5-b667-2cee62b15647

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7) (large₂ : SizeData₂ D) (X : DivX D) (Lc : Loc D X)
namespace Formalism.MainNotions.placeRankTwoOne
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {P : ParameterChoice' D large₂} (T : ParamsT D large₂ P) : PP D large₂ T.CP T.eP = T.PP := by
  rw [T.PP_eq]
  rfl
end Formalism.MainNotions.placeRankTwoOne
