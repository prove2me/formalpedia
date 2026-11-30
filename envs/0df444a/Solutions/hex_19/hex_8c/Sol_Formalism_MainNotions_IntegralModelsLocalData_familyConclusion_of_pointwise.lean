-- Prove2me | solution 1 for Formalism.MainNotions.IntegralModelsLocalData.familyConclusion_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:31:20.069903+00:00
-- url     : https://prove2.me/submissions/d3e6b644-eb59-4bbb-a35f-fe2302ab1281

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralModelsLocalData
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts
variable (D : D7) (XD : DivX D) (X : Prov D XD)
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ∀ x (i : Fm.Ix x), Prov (Fm.D x i) (Fm.X x i))
namespace Formalism.MainNotions.IntegralModelsLocalData
theorem _root_.solution (h : OrbitValuationBound Fm XF) : familyPoincareExtensionAndPointBounds Fm (fun x _ i => XF x i) := fun x _ i => h x i
end Formalism.MainNotions.IntegralModelsLocalData
