-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bc_old
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:35:25.505163+00:00
-- url     : https://prove2.me/submissions/2f09abc8-b49a-41cd-86b2-d9bf1946cb38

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
import Theorems.hex_5b.hex_a0.Thm_Formalism_MainNotions_G_TopChoiceBounds_mod_eq_sub_of_lt_two_mul_alt
import Theorems.hex_8c.hex_25.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_fwd_le
import Theorems.hex_b9.hex_6a.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_fwd_gt
import Theorems.hex_ab.hex_12.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_sub
import Theorems.hex_cb.hex_1c.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_hyps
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {n' : ℕ} {TT : Finset (Fin n')} {r L₁ L₂ u M₀ G' N₁ : ℕ} (hr : 1 ≤ r)
    (h : OrbitRaw n' TT r L₁ L₂ u M₀ G' N₁) : EarliestMaximumFar n' (TT.map Fin.valEmbedding) r L₁ := by
  obtain ⟨c0, c1, c2, c3⟩ := bc_hyps h
  obtain ⟨hL, hLu, _, h3, hg⟩ := h
  intro i hi
  have hin : i < n' := Finset.mem_range.mp (bc_sub TT hi)
  have hL1n : L₁ < n' := by omega
  have hi0 : (if L₁ ≤ i then i - L₁ else i + n' - L₁) < n' := by split_ifs <;> omega
  have hA := hg.1 _ hi0
  refine lt_of_le_of_lt (le_trans (Finset.card_le_card ?_) hA) (by omega)
  intro y hy
  obtain ⟨hyT, _, hd1, hd2⟩ := Finset.mem_filter.mp hy
  have hyn : y < n' := Finset.mem_range.mp (bc_sub TT hyT)
  refine Finset.mem_inter.mpr ⟨hyT, ?_⟩
  unfold Formalism.G0.window
  refine Finset.mem_image.mpr ⟨L₁ - fwd n' y i, Finset.mem_range.mpr (by omega), ?_⟩
  rcases lt_trichotomy y i with hlt | heq | hgt
  · rw [bc_fwd_le hin hlt.le] at hd1 hd2 ⊢
    split_ifs with hc
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [mod_eq_sub_of_lt_two_mul_alt (by omega) (by omega)]; omega
  · subst heq
    rw [bc_fwd_le hin le_rfl] at hd1
    omega
  · rw [bc_fwd_gt hyn hgt] at hd1 hd2 ⊢
    rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
end Formalism.MainNotions.G.TopChoiceBounds
