-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.thrLP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:56:48.186173+00:00
-- url     : https://prove2.me/submissions/7650d4da-b069-42e8-a14a-ac3ba185c7c9

import Definitions.hex_8b.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SegStartSpec
import Definitions.hex_8d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OddTops
import Definitions.hex_35.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThrLPOf
import Theorems.hex_53.hex_92.Thm_Formalism_MainNotions_flipOneThree_Pf_TLP_pos
import Theorems.hex_e4.hex_70.Thm_Formalism_MainNotions_flipOneThree_Pf_D1nn_of
import Theorems.hex_02.hex_bf.Thm_Formalism_MainNotions_flipOneThree_Pf_base_of
import Theorems.hex_31.hex_79.Thm_Formalism_MainNotions_flipOneThree_Pf_dle_of
import Theorems.hex_ac.hex_f6.Thm_Formalism_MainNotions_flipOneThree_Pf_eps_of
import Theorems.hex_e1.hex_1e.Thm_Formalism_MainNotions_flipOneThree_Pf_four_depth_lt_conductor_of_bounds
import Theorems.hex_ef.hex_6e.Thm_Formalism_MainNotions_flipOneThree_Pf_lowa_of
import Theorems.hex_7f.hex_fb.Thm_Formalism_MainNotions_flipOneThree_Pf_lowb_of
import Theorems.hex_d6.hex_4b.Thm_Formalism_MainNotions_flipOneThree_Pf_second_moment_of_columns
import Theorems.hex_af.hex_be.Thm_Formalism_MainNotions_flipOneThree_Pf_tle_of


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
theorem _root_.solution (hO : RestOddTops) (K : Cst) (hK : K.Pos) : TransportedAlt K (FactsLP K) := by
  have hK' := hK
  unfold Cst.Pos at hK'
  have hCt : 0 < K.Ct := hK'.2.2.2.2.2.2.2.1
  refine ⟨K.TLP, 4 * K.Ct + 4, TLP_pos K, by linarith, ?_⟩
  intro CH hCH C hC X h
  have B := base_of K hK CH hCH X h
  have h' := h
  unfold Dat.Hyp HypI at h'
  obtain ⟨-, -, -, -, -, -, hm, -, hb, -, -, -, -, -, -, -, -, -, -, -, -, -, hcs, -⟩ := h'
  have hd := dle_of hK hCH h B
  have hp := B.hp25
  exact
    { cst := hcs
      bpos := hb
      ppos := by exact_mod_cast (show (0 : ℝ) < X.p by linarith)
      m2 := by omega
      D1nn := D1nn_of hK B
      four_depth_lt_conductor := four_depth_lt_conductor_of_bounds hd hcs
      dle := hd
      a8 := second_moment_of_columns hCH B
      eps := eps_of hCH B
      lowa := lowa_of B
      lowb := lowb_of h
      tle := fun aw bw hw => tle_of hO hK hC h B aw bw hw }
end Formalism.MainNotions.flipOneThree.Pf
