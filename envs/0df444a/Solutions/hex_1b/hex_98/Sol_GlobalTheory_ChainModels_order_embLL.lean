-- Prove2me | solution 1 for GlobalTheory.ChainModels.order_embLL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:26.451218+00:00
-- url     : https://prove2.me/submissions/2e2e76e1-edce-4079-9ba4-8f7c2aa0d4e3

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_83.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodParDualPar
import Definitions.hex_49.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodParameterFirstSpace
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_b9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodParParBLast
import Theorems.hex_b3.hex_95.Thm_GlobalTheory_ChainModels_labE_lab_embLL
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a7.hex_01.Thm_GlobalTheory_HolDict_isEnum_holPar_kapW
import Theorems.hex_f7.hex_33.Thm_GlobalTheory_RealGeo_FrameModels_sig_add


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
theorem _root_.solution (D : D7) (i : Fin D.R.m) (M : DSModel (Wc D i) (parAt (Wc D i) D.what₂.embLL)) (τ : D.what₂.Tau)
    (a : Fin (Wc D i).rank) : M.ε τ a = decide ((a : ℕ) < ((Wc D i).sig (tauE D τ)).1) := by
  have he := M.enum τ
  have e : parAt (Wc D i) D.what₂.embLL τ = Formalism.L2.NTheta.holPar _ _ (kapAt (Wc D i) D.what₂.embLL τ) :=
    if_pos (labE_lab_embLL D τ)
  rw [e] at he
  exact (GlobalTheory.HolDict.isEnum_holPar_kapW _ (Formalism.IndefR.FWT.rank_Wc i) (GlobalTheory.RealGeo.FrameModels.sig_add i τ) he a).2
end GlobalTheory.ChainModels
