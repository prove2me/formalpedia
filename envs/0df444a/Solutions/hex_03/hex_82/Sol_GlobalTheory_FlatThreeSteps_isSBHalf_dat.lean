-- Prove2me | solution 1 for GlobalTheory.FlatThreeSteps.isSBHalf_dat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:44:02.970227+00:00
-- url     : https://prove2.me/submissions/3a7e8e87-4d5b-471f-afce-06be744fda61

import Mathlib
import Definitions.hex_2c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuppAtMul
import Definitions.hex_03.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SqEqOneOfFixDat
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_14.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatVectorThreeStepsConjugatePlaces
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d4.hex_20.Thm_GlobalTheory_ExportSeries_SplitSet_isIdemSum
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_18.Thm_GlobalTheory_PlaceDatum_exists_den_frMapO
import Theorems.hex_5d.hex_f2.Thm_GlobalTheory_PlaceDatum_exists_nsmul_of_frMapO
import Theorems.hex_79.hex_39.Thm_GlobalTheory_PlaceDatum_frMapO_add
import Theorems.hex_04.hex_d2.Thm_GlobalTheory_PlaceDatum_infPart_of_half
import Theorems.hex_46.hex_f9.Thm_GlobalTheory_PlaceDatum_isSBHalf_of_red
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_fd.hex_d9.Thm_GlobalTheory_PlaceVec_idemSum_infPart
import Theorems.hex_c7.hex_b2.Thm_GlobalTheory_PlaceVec_isSBHalf_of_red
import Theorems.hex_ac.hex_e9.Thm_GlobalTheory_PrincipalCompletion_fg
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.ExportSeries
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.ConjTwist (BaseOf UnitOff)
open GlobalTheory.FlatVecSum (princ)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
open GlobalTheory.BigOn.Exp.TupLe.Swap
open GlobalTheory GlobalTheory.FlatThreeSteps
open Formalism.L2.NTheta (IsIdemAt)
open GlobalTheory.TwoStepModel GlobalTheory.FlatVecSum
variable {D : D7} {S T : HSp D} {F : Frame S T}
namespace GlobalTheory.FlatThreeSteps
theorem _root_.solution (hF : F.Good) {Q : Finset (Pl D.host.E)} (hQ : SplitSet Q) {ω : Reds D T.rank S.rank → ℂ}
    (hω : ∀ y y', (∀ PP ∈ Q, y PP = y' PP) → ω y = ω y') : IsSBHalf (idem Q) F.lat (dat F Q ω) := by
  have hinf := GlobalTheory.PlaceVec.idemSum_infPart hQ.isIdemSum
  refine GlobalTheory.PlaceDatum.isSBHalf_of_red _ _ (frMapO S T F.βS F.βT) (GlobalTheory.PlaceDatum.frMapO_add _ _)
      (GlobalTheory.PlaceDatum.exists_den_frMapO hF.sdS.1.fg hF.sdT.1.fg _ _) ?_ Q ω hω
  obtain ⟨K, hK, h'⟩ := GlobalTheory.PlaceDatum.exists_nsmul_of_frMapO hF.sdS.1 hF.sdT.1 F.βS F.βT
  exact ⟨K, hK, fun t ht => h' t (GlobalTheory.PlaceDatum.infPart_of_half hinf ht)⟩
end GlobalTheory.FlatThreeSteps
