-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Scale_w___le_a_2f8afd085374
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:35:33.464622+00:00
-- url     : https://prove2.me/submissions/47382d6c-97b9-4024-a993-9e46c81e637c

import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Mathlib.Tactic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.Scale
variable (s : Scale)
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) : s.w'' n ≤ s.a  := by
  have hx : 0 < s.x := lt_trans one_pos s.one_lt_alt
  have hb : 0 < s.b := Real.exp_pos _
  have ha : 0 < s.a := mul_pos hx hb
  have hX : 1 ≤ s.X' := Real.one_le_exp (Real.rpow_nonneg hx.le _)
  have hb' : 0 < s.b' := div_pos ha (lt_of_lt_of_le one_pos hX)
  have hb'a : s.b' ≤ s.a := div_le_self ha.le hX
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hxn : 1 ≤ s.x * n := by nlinarith [s.one_lt_alt]
  have hw : s.w'' n ≤ s.b' := div_le_self hb'.le hxn
  exact hw.trans hb'a



