-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.KLxMu_eq_KL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:29:21.209152+00:00
-- url     : https://prove2.me/submissions/e3cbc93b-950e-4f35-b440-ad618de308a9

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_9d.hex_7d.Thm_Formalism_MainNotions_G_CmpJ_KLxMu_eq
import Theorems.hex_f0.hex_61.Thm_Formalism_BasicNotions_MemberForms_KL_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {D : D7} (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup)
variable {Tw u μ}
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (j : ℕ) (hK : (Tw.fm u μ).KRat j) : KLxMu Tw u μ j = (Tw.fm u μ).KL j hK :=
  LinearMap.ext fun x => KLxMu_eq j x _ ((Tw.fm u μ).KL_spec j hK x)
end Formalism.MainNotions.G.CmpJ
