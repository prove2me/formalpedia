-- Prove2me | solution 2 for P2M_Formalism_BasicNotions_Scale_w___le_b__488e12176d7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:38:47.913839+00:00
-- url     : https://prove2.me/submissions/0b7ba36b-62b7-4409-b422-c7406a9cf556

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_ef.hex_b4.Thm_P2M_Formalism_BasicNotions_Scale_b__pos_5d75e43c1a7c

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
namespace Formalism.BasicNotions.Scale
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) : s.w'' n ≤ s.b' := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ s.x * n := by nlinarith [s.one_lt_alt]
  exact div_le_self s.b'_pos.le h2
end Formalism.BasicNotions.Scale
