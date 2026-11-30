-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.wts_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:27:46.733453+00:00
-- url     : https://prove2.me/submissions/4d9fcf4f-9b9f-4faa-8d1f-8e60332b01a6

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_f8.hex_85.Thm_Formalism_MainNotions_flipTwoThree_top_is_tau_one_place
import Theorems.hex_e5.hex_00.Thm_Formalism_MainNotions_flipTwoThree_five_le_k
import Theorems.hex_80.hex_b7.Thm_Formalism_MainNotions_flipTwoThree_wJ_real
import Theorems.hex_f5.hex_63.Thm_Formalism_MainNotions_flipTwoThree_lam_top
import Theorems.hex_9a.hex_88.Thm_Formalism_MainNotions_flipTwoThree_lam_off
import Theorems.hex_99.hex_a6.Thm_Formalism_MainNotions_flipTwoThree_base_sizes2
import Theorems.hex_fb.hex_6e.Thm_Formalism_MainNotions_flipTwoThree_sub_aux
import Theorems.hex_f9.hex_5f.Thm_Formalism_MainNotions_flipTwoThree_weights_in_short_window
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (hX : L.sc.x ≤ L.sc.X')
    (u : D.what₂.Word) (τ : D.what₂.Tau) : - lamCol D u τ (D.R.k - 1) ≤ wJ D u τ 0 := by
  obtain ⟨r1, r2, r3⟩ := base_sizes2 P hX
  have hm := D.R.two_le_m
  have hk := five_le_k D.R
  have key : ((-lamCol D u τ (D.R.k - 1) : ℚ) : ℝ) ≤ ((wJ D u τ 0 : ℚ) : ℝ) := by
    rw [wJ_real D u τ 0 (by omega)]
    have hs := (sub_aux D.R 0).2 (by omega)
    push_cast at hs ⊢
    by_cases hT : IsTop D τ
    · obtain ⟨t, ht⟩ := top_is_tau_one_place D τ hT
      rw [(lam_top L u τ t ht).2]
      have h1 := (L.win_top 1 (le_refl _) (by omega) τ t ht).1
      linarith
    · have h0 := (lam_off P u τ hT (D.R.k - 1) (by omega)).1
      obtain ⟨lo, l1, l2⟩ := weights_in_short_window P hX τ
      have h1 := (l2 1 (le_refl _) (by omega)).1
      linarith
  exact_mod_cast key
end Formalism.MainNotions.flipTwoThree
