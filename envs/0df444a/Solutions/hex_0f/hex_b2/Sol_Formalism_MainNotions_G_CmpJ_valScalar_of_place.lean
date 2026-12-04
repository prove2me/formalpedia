-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.valScalar_of_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:44:59.871515+00:00
-- url     : https://prove2.me/submissions/f5df1c5d-6bf2-4508-9a47-6abbbe7adeb2

import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
import Theorems.hex_65.hex_f1.Thm_Formalism_MainNotions_G_CmpJ_valScalar_of
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.L2.G.Cmp IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (v : Fin (D.gat u w h).P.nV) : ValScalar c u w h :=
  valScalar_of c u w h (haveI := ((D.gat u w h).P.setting v).frac_O; IsFractionRing.injective _ _)
end Formalism.MainNotions.G.CmpJ
