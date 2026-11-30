-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.isV_iff_even_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:03:55.119451+00:00
-- url     : https://prove2.me/submissions/012bbcb4-d86e-4b6e-a0a1-b7e59ed72510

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
import Theorems.hex_01.hex_b1.Thm_Formalism_MainNotions_G_TopChoiceBounds_base_point_add_smul
import Theorems.hex_96.hex_7f.Thm_Formalism_MainNotions_G_TopChoiceBounds_base_point_of_representative
import Theorems.hex_5c.hex_31.Thm_Formalism_MainNotions_G_TopChoiceBounds_period_eq_addOrderOf
import Theorems.hex_86.hex_3a.Thm_Formalism_MainNotions_G_TopChoiceBounds_orbit_index_injective
import Theorems.hex_51.hex_16.Thm_Formalism_MainNotions_J_frobenius_step_large_order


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
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X : Inst D L) {p : ℕ} (hc : IsResidueClassZero D p) {t0 : HH D} (ht0 : t0 ∈ reps X p) {y : ℕ}
    (hy : y < addOrderOf (hP D p)) : IsV X p (t0 + y • hP D p) ↔ Even y := by
  unfold IsV
  rw [period_eq_addOrderOf hc, J.frobenius_step_large_order hc, base_point_add_smul, base_point_of_representative X hc ht0]
  constructor
  · rintro ⟨i, hi, he, e⟩
    rw [← orbit_index_injective hi hy t0 e]
    exact he
  · intro he
    exact ⟨y, hy, he, rfl⟩
end Formalism.MainNotions.G.TopChoiceBounds
