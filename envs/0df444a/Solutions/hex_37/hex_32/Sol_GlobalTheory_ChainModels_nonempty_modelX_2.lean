-- Prove2me | solution 2 for GlobalTheory.ChainModels.nonempty_modelX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:52:09.413608+00:00
-- url     : https://prove2.me/submissions/c920a437-8f3c-445f-bb0d-b28194a41e27

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_83.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodParDualPar
import Definitions.hex_49.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodParameterFirstSpace
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_b9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodParParBLast
import Theorems.hex_7c.hex_72.Thm_GlobalTheory_ChainModels_goodPar_parB_last
import Theorems.hex_1a.hex_a1.Thm_GlobalTheory_Published_dsExists_of_discreteSeriesExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainModels
open Finset GlobalTheory.SignedHC GlobalTheory.ContragredientPar
variable {R : Ranks} (P : HCParam R)
namespace GlobalTheory.ChainModels
theorem _root_.solution (h : GlobalTheory.Published.DiscreteSeriesExists) (D : D7) :
    Nonempty (DSModel D.sp.X' (parB (Ptw D) D.R.m)) :=
  GlobalTheory.Published.dsExists_of_discreteSeriesExists h D _ _ D.sp.X'_sig (goodPar_parB_last D)
end GlobalTheory.ChainModels
