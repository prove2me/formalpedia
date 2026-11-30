-- Prove2me | solution 1 for Formalism.MainNotions.placeRankTwoOne.lift_size_of_hook_and_stirling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:47:12.930155+00:00
-- url     : https://prove2.me/submissions/86448005-28a9-4193-b3e5-ba3cf587df7b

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
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C C' : ℝ} (h : LiftSizeWithHook D large₂ C) (h2 : HookStirlingBound D large₂ C') :
    LiftSizeAtEmbedding D large₂ (C + C') := by
  intro u i hK hi s
  refine (h u i hK hi s).trans (Real.exp_le_exp.mpr ?_)
  have h3 := h2 u i hi
  have e1 : sumKerAt D u (i + 1) s = sumPhi D u (i + 1) - sumNuOm D u (i + 1) s := by
    unfold sumKerAt sumPhi sumNuOm
    rw [← Finset.sum_sub_distrib]
  have e2 : errK D large₂ (C + C') u = errK D large₂ C u + errK D large₂ C' u := by
    unfold errK
    ring
  rw [e1, e2]
  linarith
end Formalism.MainNotions.placeRankTwoOne
