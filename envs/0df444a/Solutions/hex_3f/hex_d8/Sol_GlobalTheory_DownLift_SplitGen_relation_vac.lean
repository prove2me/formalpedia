-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitGen.relation_vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:40:56.189215+00:00
-- url     : https://prove2.me/submissions/a9366476-9bcb-4e92-904f-17026f0915c4

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationSplitPlaceOffLevels
import Theorems.hex_46.hex_c5.Thm_GlobalTheory_DownLift_SplitGen_place_fin
import Theorems.hex_9e.hex_c2.Thm_GlobalTheory_DownLift_SplitGen_theta_heis
import Theorems.hex_59.hex_9e.Thm_GlobalTheory_DownLift_SplitGen_exists_invForm
import Theorems.hex_b9.hex_3e.Thm_GlobalTheory_DownLift_SplitGen_eq_zero_of_invForm
import Theorems.hex_ed.hex_10.Thm_GlobalTheory_DownLift_SplitGen_invForm_heis_heis
import Theorems.hex_8f.hex_f8.Thm_GlobalTheory_DownLift_SplitGen_halfVac_heis_off
import Theorems.hex_66.hex_d2.Thm_GlobalTheory_DownLift_SplitGen_halfVac_sum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_94.hex_9c.Thm_GlobalTheory_DownLift_GenFinite_theta_smul
import Theorems.hex_88.hex_ec.Thm_GlobalTheory_DownLift_GenFinite_theta_sum
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_88.hex_7e.Thm_GlobalTheory_SplitScalar_heisL_apply
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_31.hex_f6.Thm_GlobalTheory_SplitScalar_heisO_sum
import Theorems.hex_ab.hex_e6.Thm_GlobalTheory_WeilChange_heisO_smul
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitGen
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}
open GlobalTheory.SplitScalar
variable {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
namespace GlobalTheory.DownLift.SplitGen
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (he : IsSplitIdem D e) {f₀ φ : WO S T → ℂ} (hf₀ : HalfVac ψ S T e f₀)
    (hφ : HalfVac ψ S T e φ) {ι : Type} (s : Finset ι) (u w : ι → WO S T) (hu : ∀ i ∈ s, IsHalf (e + cA D e) (u i))
    (hw : ∀ i ∈ s, (w i).map (infPart D) = 0 ∧ ∀ a b, (e + cA D e) * w i a b = 0)
    (hrel : ∀ a : ι → ℂ, ∑ i ∈ s, a i • heisO ψ S T (w i) f₀ = 0 → ∑ i ∈ s, a i • heisO ψ S T (w i) φ = 0)
    (a : ι → ℂ) (h : ∑ i ∈ s, a i • heisO ψ S T (u i) (heisO ψ S T (w i) f₀) = 0) :
    ∑ i ∈ s, a i • heisO ψ S T (u i) (heisO ψ S T (w i) φ) = 0 := by
  have v : ∀ {g}, HalfVac ψ S T e g → ∀ i ∈ s, HalfVac ψ S T e (heisO ψ S T (w i) g) := fun hg i hi =>
    halfVac_heis_off hψ he hg (hw i hi).1 (hw i hi).2
  refine eq_zero_of_invForm hψ he (theta_sum _ _ φ hφ.1 fun i hi =>
    theta_smul _ (theta_heis hψ (v hφ i hi).1 (place_fin he (hu i hi)))) fun ℓ hℓ x hx => ?_
  choose! c hc using fun i hi => invForm_heis_heis hψ he hx (hu i hi)
  have key : ∀ ℓ, InvForm ψ S T e ℓ → ∀ {g}, HalfVac ψ S T e g →
      ℓ (heisO ψ S T x (∑ i ∈ s, a i • heisO ψ S T (u i) (heisO ψ S T (w i) g))) =
        ℓ (∑ i ∈ s, (a i * c i) • heisO ψ S T (w i) g) := fun ℓ hℓ g hg => by
    rw [heisO_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [heisO_smul, map_smul, map_smul, hc i hi ℓ hℓ _ (v hg i hi), smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [key ℓ hℓ hφ, hrel, map_zero]
  by_contra hne
  obtain ⟨ℓ', h1, h2⟩ := exists_invForm hψ he (halfVac_sum s _ hf₀.1 (v hf₀)) hne
  apply h2
  rw [← key ℓ' h1 hf₀, h, ← heisL_apply, map_zero, map_zero]
end GlobalTheory.DownLift.SplitGen
