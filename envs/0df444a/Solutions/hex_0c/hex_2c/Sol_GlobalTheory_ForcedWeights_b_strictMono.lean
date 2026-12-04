-- Prove2me | solution 1 for GlobalTheory.ForcedWeights.b_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:02:27.385084+00:00
-- url     : https://prove2.me/submissions/cafe3bee-c49f-4998-8440-9de2ced8bf24

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_9d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamGeoEqFormula
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Theorems.hex_dc.hex_df.Thm_GlobalTheory_ForcedWeights_eb
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ForcedWeights
variable {R : Ranks} (P : HCParam R)
namespace GlobalTheory.ForcedWeights
theorem _root_.solution : StrictMono P.b := by
  intro i j hij
  have ht : (0 : ℚ) ≤ R.t := by positivity
  have := eb P hij
  have := P.gap_be i
  linarith
end GlobalTheory.ForcedWeights
