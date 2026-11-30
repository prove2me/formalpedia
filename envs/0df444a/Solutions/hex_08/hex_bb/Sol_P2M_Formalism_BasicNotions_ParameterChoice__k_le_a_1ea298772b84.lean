-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_ParameterChoice__k_le_a_1ea298772b84
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:18:02.958062+00:00
-- url     : https://prove2.me/submissions/b3bf3b15-1d44-4aff-98f1-a1f3eb173ad9

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_b4.hex_09.Thm_P2M_Formalism_BasicNotions_ParameterChoice__Sc_ge_a79d0a11d79d
import Theorems.hex_af.hex_77.Thm_P2M_Formalism_BasicNotions_ParameterChoice__kSc_le_a_e2f254362643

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
open Formalism.BasicNotions.ParameterChoice'
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.BasicNotions.ParameterChoice'
theorem _root_.solution (P : ParameterChoice' D L) : (D.R.k : ℝ) ≤ L.sc.a := by
  have h1 := P.kSc_le_a
  have h2 := P.Sc_ge
  have h3 := P.five_le_k
  nlinarith
end Formalism.BasicNotions.ParameterChoice'
