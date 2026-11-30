-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.fixed_weight_facts_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:25:48.41164+00:00
-- url     : https://prove2.me/submissions/9dbc29c9-c6c0-4a74-a968-486459544a8f

import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
import Definitions.hex_6d.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdFixedWeightFacts
import Theorems.hex_b7.hex_d4.Thm_Formalism_MainNotions_flipOneThree_Pf_jFacts_of
import Theorems.hex_48.hex_d0.Thm_Formalism_MainNotions_flipOneThree_Pf_cb_of
import Theorems.hex_e0.hex_a8.Thm_Formalism_MainNotions_flipOneThree_Pf_D0nn_of
import Theorems.hex_3c.hex_0a.Thm_Formalism_MainNotions_flipOneThree_Pf_small_depth_le_large_depth
import Theorems.hex_a7.hex_b6.Thm_Formalism_MainNotions_flipOneThree_Pf_winA_of
import Theorems.hex_ed.hex_dc.Thm_Formalism_MainNotions_flipOneThree_Pf_winB_of
import Theorems.hex_fd.hex_ed.Thm_Formalism_MainNotions_flipOneThree_Pf_jA_of
import Theorems.hex_d2.hex_62.Thm_Formalism_MainNotions_flipOneThree_Pf_jB_of
import Theorems.hex_26.hex_fe.Thm_Formalism_MainNotions_flipOneThree_Pf_degree_sum_le_eight_mul
import Theorems.hex_e4.hex_70.Thm_Formalism_MainNotions_flipOneThree_Pf_D1nn_of
import Theorems.hex_02.hex_bf.Thm_Formalism_MainNotions_flipOneThree_Pf_base_of
import Theorems.hex_31.hex_79.Thm_Formalism_MainNotions_flipOneThree_Pf_dle_of
import Theorems.hex_e1.hex_1e.Thm_Formalism_MainNotions_flipOneThree_Pf_four_depth_lt_conductor_of_bounds
import Theorems.hex_38.hex_c0.Thm_Formalism_MainNotions_flipOneThree_Pf_hyp_round


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Cst} (hK : K.Pos) {CH : ℝ} (hCH : K.TM ≤ CH) {X : Dat} (h : X.Hyp K.C₀ CH) : FixedWeightNumericalFacts K X := by
  have hT : K.TLP ≤ CH := le_trans (le_max_left _ _) hCH
  have B := base_of K hK CH hT X h
  have J := jFacts_of hK hCH h B
  have hd := dle_of hK hT h B
  have hcs : 8 * (X.Dp + 1) ≤ X.cStar := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h4 := four_depth_lt_conductor_of_bounds hd hcs
  have h1nn := D1nn_of hK B
  have hm : 2 * X.N₁ + 2 ≤ X.m := h.2.2.2.2.2.2.1
  exact ⟨hyp_round hK hCH h B, cb_of B, by linarith [small_depth_le_large_depth K X], D0nn_of hK B, by linarith, by linarith [J.j3],
    winA_of B J, winB_of J, jA_of B J, jB_of B J, degree_sum_le_eight_mul B J, by omega⟩
end Formalism.MainNotions.flipOneThree.Pf
