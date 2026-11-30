-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_DIS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:17.803651+00:00
-- url     : https://prove2.me/submissions/0001bde3-6bd1-4bbb-aed9-6090db2c4f9c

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
import Theorems.hex_db.hex_05.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_chain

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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {S KD Np E lb : ℝ} (hS : 40 ≤ S) (hK0 : 0 ≤ KD) (hK : KD ≤ S) (hN0 : 0 ≤ Np) (hN : Np ≤ 40 * S)
    (hE0 : 0 ≤ E) (hE : E ≤ S ^ 8) (hl0 : 0 ≤ lb) (hl : lb ≤ S) : ((⌈KD * Np * E * lb⌉₊ : ℕ) : ℝ) ≤ S ^ 13 := by
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h1 : KD * Np * E * lb ≤ S * (40 * S) * S ^ 8 * S :=
    mul_le_mul (mul_le_mul (mul_le_mul hK hN hN0 hS0) hE hE0 (by positivity)) hl hl0 (by positivity)
  have h0 : 0 ≤ KD * Np * E * lb := by positivity
  have h2 := Nat.ceil_lt_add_one h0
  have c11 := bt_chain hS 11
  norm_num at c11
  have e : S * (40 * S) * S ^ 8 * S = 40 * S ^ 11 := by ring
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have c12 := bt_chain hS 12
  norm_num at c12
  have b4 : (1 : ℝ) ≤ S ^ 12 := one_le_pow₀ hS1
  linarith
end Formalism.MainNotions.G.TopChoiceBounds
