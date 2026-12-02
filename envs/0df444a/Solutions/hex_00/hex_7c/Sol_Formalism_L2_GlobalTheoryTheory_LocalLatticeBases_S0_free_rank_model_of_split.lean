-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.free_rank_model_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:09:43.464442+00:00
-- url     : https://prove2.me/submissions/1d82b7f0-8acb-47a4-baf7-ee7a11e61244

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_52.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_8f.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CoordMapInjective
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_69.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_DiamondCommDistinctPlaces
import Definitions.hex_42.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalDiamondOfSplitIdempotent
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Theorems.hex_e9.hex_d5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_free_rank_model_of_diamonds
import Theorems.hex_3a.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_elements_of_split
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (Tf : Forms0 D u) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (hs : SplitAtT Tf.atT) :
    Nonempty (FreeRankModel (D.mem u).A) :=
  free_rank_model_of_diamonds Tf hS (diamond_elements_of_split Tf hs)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
