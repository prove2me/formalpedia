-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.thm0Concl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:18:22.465772+00:00
-- url     : https://prove2.me/submissions/d8dadf10-a48b-49ba-a424-72da34a24e31

import Definitions.hex_a9.hex_ae.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QlenEqZeroOfLe
import Definitions.hex_eb.hex_61.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_Thm0ConclOf
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Theorems.hex_0a.hex_f8.Thm_Formalism_MainNotions_Gaps_T0_thm0Concl_of
import Theorems.hex_28.hex_32.Thm_Formalism_MainNotions_Gaps_T0_thm0Local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution : Thm0Concl (D := D) (B := B) (P := P) (j := j) := thm0Concl_of thm0Local
end Formalism.MainNotions.Gaps.T0
