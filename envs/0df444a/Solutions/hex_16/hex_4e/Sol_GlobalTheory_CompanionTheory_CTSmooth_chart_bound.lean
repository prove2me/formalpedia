-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTSmooth.chart_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:11:50.09021+00:00
-- url     : https://prove2.me/submissions/95e9eea1-ac55-4ff5-b7e2-ee898beb5751

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnipotentIntegralVariant
import Theorems.hex_ef.hex_aa.Thm_GlobalTheory_CompanionTheory_CTSmooth_jointCont
import Theorems.hex_0f.hex_a6.Thm_GlobalTheory_CompanionTheory_CTSmooth_chart_periodic
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_11.hex_fe.Thm_Formalism_IndefR_Eqv_G5_adl_cocompact
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_f1.hex_92.Thm_GlobalTheory_CuspRep_JointCont_chart_mul_finGL_of_fix
import Theorems.hex_ba.hex_81.Thm_GlobalTheory_CuspRep_JointCont_continuous_finPart
import Theorems.hex_07.hex_31.Thm_GlobalTheory_CuspRep_JointCont_continuous_infPart
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_CuspRep_JointCont_unip_mul_eq
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Topology Filter Metric
open GlobalTheory.CuspRep.JointCont (finPart infPart unip_mul_eq continuous_infPart continuous_finPart chart_mul_finGL_of_fix)
open GlobalTheory.ThetaPull (invL invL_smooth)
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
namespace GlobalTheory.CompanionTheory.CTSmooth
theorem _root_.solution {φ : Sm E a} (hφ : LO φ) (g : GA E a) {S : Set (Lie E a)} (hS : IsCompact S)
    (hSi : S ⊆ invSet E a) : ∃ C, ∀ x : BlockIx a r → Ad E, ∀ y ∈ S, ‖chart φ.1 (unip x * g) y‖ ≤ C := by
  obtain ⟨K, hK, hcov⟩ := Formalism.IndefR.Eqv.G5.adl_cocompact (F := E)
  have hKc : IsCompact ((Set.univ.pi fun _ : BlockIx a r => K) ×ˢ S) := (isCompact_univ_pi fun _ => hK).prod hS
  have hsub : (Set.univ.pi fun _ : BlockIx a r => K) ×ˢ S ⊆ Set.univ ×ˢ invSet E a :=
    Set.prod_mono (Set.subset_univ _) hSi
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn ((jointCont (r := r) hφ g).mono hsub)
  refine ⟨C, fun x y hy => ?_⟩
  choose q hq using fun p => hcov (x p)
  have hx : (fun p => algebraMap E (Ad E) (q p)) + (fun p => x p - algebraMap E (Ad E) (q p)) = x :=
    funext fun p => add_sub_cancel _ _
  have e := congrFun (chart_periodic hφ g q fun p => x p - algebraMap E (Ad E) (q p)) y
  rw [hx] at e
  rw [e]
  exact hC ((fun p => x p - algebraMap E (Ad E) (q p)), y) ⟨fun p _ => hq p, hy⟩
end GlobalTheory.CompanionTheory.CTSmooth
