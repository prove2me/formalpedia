-- Prove2me | solution 1 for GlobalTheory.FlatThreeSteps.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:44:10.130706+00:00
-- url     : https://prove2.me/submissions/1e5ae32e-848a-48b9-be86-4910f46bbd7b

import Mathlib
import Definitions.hex_2c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuppAtMul
import Definitions.hex_03.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SqEqOneOfFixDat
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_14.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatVectorThreeStepsConjugatePlaces
import Theorems.hex_3a.hex_5a.Thm_GlobalTheory_FlatThreeSteps_isThetaAt_of_model
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_fa.hex_54.Thm_GlobalTheory_ExportSeries_isPlaceModel_comp_restrictHalf
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_16.hex_90.Thm_GlobalTheory_TwoStepModel_isPlaceModel_comp_tensorHalf
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
theorem _root_.solution (hF : F.Good) {a b : AE D} (ha : a * a = a) (hb : b * b = b) (hab : a * b = 0) (hinf : infPart D b = 0)
    {f₀ Ψ : WO S T → ℂ} {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)}
    (hT : IsPlaceModel F.ψ (symplO S T) (heisO F.ψ S T) (a + b) F.lat 1 f₀ Tm) (hΨ : IsSBHalf b F.lat Ψ) :
    ∃ f, IsThetaAt F.ψ (symplO S T) (heisO F.ψ S T) b F.lat 1 f₀ Ψ f ∧
      IsPlaceModel F.ψ (symplO S T) (heisO F.ψ S T) a F.lat 1 f (Tm ∘ₗ tensorHalf a b Ψ) := by
  have hΛ : ∀ a : AE D, a * a = a → ∀ u ∈ F.lat, a • u ∈ F.lat := fun a ha u hu => GlobalTheory.PlaceModelSum.idem_smul_latO ha hu
  refine ⟨_, ?_, isPlaceModel_comp_tensorHalf ha hb hab hΛ hΨ hT⟩
  rw [add_comm] at hT
  exact isThetaAt_of_model hF hb hinf (isPlaceModel_comp_restrictHalf hb ha (by rw [mul_comm, hab]) hΛ hT) hΨ
end GlobalTheory.FlatThreeSteps
