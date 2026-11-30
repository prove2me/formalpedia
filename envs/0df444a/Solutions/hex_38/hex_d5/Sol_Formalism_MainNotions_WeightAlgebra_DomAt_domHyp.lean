-- Prove2me | solution 1 for Formalism.MainNotions.WeightAlgebra.DomAt.domHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:54.279847+00:00
-- url     : https://prove2.me/submissions/1d7f3a86-a4ce-4c34-922d-903087b1f382

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] PJ.rF PJ.aF PJ.aFO PJ.stF
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.WeightAlgebra
namespace DomAt
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {j nW : ℕ} {CP : ℝ} (h : DomAt D large₂ j nW CP) : DomHyp D large₂ j nW := ⟨CP, h⟩
end DomAt
end Formalism.MainNotions.WeightAlgebra
