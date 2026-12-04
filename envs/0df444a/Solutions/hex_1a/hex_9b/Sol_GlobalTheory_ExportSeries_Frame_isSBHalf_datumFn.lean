-- Prove2me | solution 1 for GlobalTheory.ExportSeries.Frame.isSBHalf_datumFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:35:00.784483+00:00
-- url     : https://prove2.me/submissions/b465af5e-fe99-457e-8596-8ed87e868d48

import Mathlib
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_96.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap
import Theorems.hex_53.hex_78.Thm_GlobalTheory_ExportSeries_PlacesOK_isOrthSum
import Theorems.hex_cb.hex_d9.Thm_GlobalTheory_ExportSeries_isSBHalf_mul
import Theorems.hex_af.hex_18.Thm_GlobalTheory_PlaceDatum_exists_den_frMapO
import Theorems.hex_5d.hex_f2.Thm_GlobalTheory_PlaceDatum_exists_nsmul_of_frMapO
import Theorems.hex_79.hex_39.Thm_GlobalTheory_PlaceDatum_frMapO_add
import Theorems.hex_04.hex_d2.Thm_GlobalTheory_PlaceDatum_infPart_of_half
import Theorems.hex_46.hex_f9.Thm_GlobalTheory_PlaceDatum_isSBHalf_of_red
import Theorems.hex_bb.hex_24.Thm_GlobalTheory_PlaceDatum_omegaG_congr
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_eq
import Theorems.hex_40.hex_b5.Thm_GlobalTheory_PlaceVec_frMapAdj_add
import Theorems.hex_dd.hex_be.Thm_GlobalTheory_PlaceVec_frMapAdj_down
import Theorems.hex_c9.hex_f5.Thm_GlobalTheory_PlaceVec_frMapAdj_up
import Theorems.hex_c7.hex_b2.Thm_GlobalTheory_PlaceVec_isSBHalf_of_red


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D}
open GlobalTheory.ExportSeries.Frame
variable {F : Frame S T} {G : TypeDat D T.rank} {Q : Finset (Pl D.host.E)} {ω : Reds D T.rank S.rank → ℂ}
namespace GlobalTheory.ExportSeries.Frame
theorem _root_.solution (hF : F.Good) (h : PlacesOK G.Pg Q) (hω : ∀ y y', (∀ PP ∈ Q, y PP = y' PP) → ω y = ω y') :
    IsSBHalf (halfIdem G.Pg Q) F.lat (F.datumFn G Q ω) := by
  have hinf := h.isOrthSum.1.infPart_eq
  refine isSBHalf_mul
    (GlobalTheory.PlaceVec.isSBHalf_of_red hF.sdS.1 hF.sdT.1 hinf (frMapAdj S T F.βS F.βT) (GlobalTheory.PlaceVec.frMapAdj_add S T _ _)
      (GlobalTheory.PlaceVec.frMapAdj_up S T _ _) (GlobalTheory.PlaceVec.frMapAdj_down S T _ _) G.Pg (omegaG G.levT G.muC)
      (GlobalTheory.PlaceDatum.omegaG_congr G.levT G.muC))
    (GlobalTheory.PlaceDatum.isSBHalf_of_red _ _ (frMapO S T F.βS F.βT) (GlobalTheory.PlaceDatum.frMapO_add _ _)
      (GlobalTheory.PlaceDatum.exists_den_frMapO hF.sdS.1.fg hF.sdT.1.fg _ _) ?_ Q ω hω)
  obtain ⟨K, hK, h'⟩ := GlobalTheory.PlaceDatum.exists_nsmul_of_frMapO hF.sdS.1 hF.sdT.1 F.βS F.βT
  exact ⟨K, hK, fun t ht => h' t (GlobalTheory.PlaceDatum.infPart_of_half hinf ht)⟩
end GlobalTheory.ExportSeries.Frame
