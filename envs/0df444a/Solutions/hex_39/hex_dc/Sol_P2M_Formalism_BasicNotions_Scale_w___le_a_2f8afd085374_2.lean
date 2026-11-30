-- Prove2me | solution 2 for P2M_Formalism_BasicNotions_Scale_w___le_a_2f8afd085374
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:32.251387+00:00
-- url     : https://prove2.me/submissions/32cc3a1d-fa61-49cc-831c-6de50c06bc1c

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_4a.hex_39.Thm_P2M_Formalism_BasicNotions_Scale_b__le_a_dfe498fada0b
import Theorems.hex_1c.hex_0b.Thm_P2M_Formalism_BasicNotions_Scale_w___le_b__488e12176d7c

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
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) : s.w'' n ≤ s.a := (s.w''_le_b' n hn).trans s.b'_le_a
end Formalism.BasicNotions.Scale
