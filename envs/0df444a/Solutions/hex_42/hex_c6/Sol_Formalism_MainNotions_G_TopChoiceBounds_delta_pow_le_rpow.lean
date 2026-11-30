-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.delta_pow_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:07:29.058134+00:00
-- url     : https://prove2.me/submissions/35e09ab9-1d46-492c-b636-9b3aa8be5f58

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Formalism.G0
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (s : Scale) : s.delta1 ^ (KG s) ≤ s.x ^ (-(hG s + 2)) := by
  have hx0 : 0 < s.x := lt_trans one_pos s.one_lt_alt
  have he := s.eps_pos
  unfold Scale.delta1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  apply Real.rpow_le_rpow_of_exponent_le s.one_lt_alt.le
  have hK : 8 * (hG s + 2) / s.eps ≤ (KG s : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ he] at hK
  nlinarith
end Formalism.MainNotions.G.TopChoiceBounds
