-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitGen.lat_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:34:42.399229+00:00
-- url     : https://prove2.me/submissions/504d5d5f-e5a5-44a0-9d1f-39d4e57b7309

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
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_69.hex_ea.Thm_GlobalTheory_LatFinMod_latO_finite_mod
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_LatVac_latO_selfDual_approx_sign
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_aa.hex_89.Thm_GlobalTheory_PlaceModel_coe_latFrame
import Theorems.hex_6e.hex_2c.Thm_GlobalTheory_PlaceModel_idem_smul_mem
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_ee.hex_6d.Thm_GlobalTheory_SplitCentral_cA_cA
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_d7.hex_71.Thm_GlobalTheory_SplitDualLat_cA_cA
import Theorems.hex_c5.hex_b7.Thm_GlobalTheory_SplitOnto_cA_cA
import Theorems.hex_52.hex_3b.Thm_GlobalTheory_SplitScalar_exists_dual_half
import Theorems.hex_d1.hex_32.Thm_GlobalTheory_SplitScalar_idem_smul_mem
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_SplitScalar_isHalf_smul
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_29.hex_64.Thm_GlobalTheory_SplitScalar_psi_skew_ne
import Theorems.hex_2f.hex_0c.Thm_GlobalTheory_VacInert_cA_cA
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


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
namespace GlobalTheory.DownLift.SplitGen
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (S T : HSp D) (he : IsSplitIdem D e) :
    (∀ u ∈ lat0 S T, e • u ∈ lat0 S T) ∧
    (∀ x ∈ lat0 S T, IsHalf e x → ∀ y ∈ lat0 S T, IsHalf (cA D e) y → ψ (symplO S T x y) = 1) ∧
    (∀ y, IsHalf (cA D e) y → (∀ x ∈ lat0 S T, IsHalf e x → ψ (symplO S T x y) = 1) → y ∈ lat0 S T) ∧
    (∀ x, IsHalf e x → (∀ y ∈ lat0 S T, IsHalf (cA D e) y → ψ (symplO S T x y) = 1) → x ∈ lat0 S T) ∧
    (∀ k : ℕ, 0 < k → ∃ R : Finset (WO S T), ∀ u ∈ lat0 S T, IsHalf e u →
      ∃ r ∈ R, ∃ v ∈ lat0 S T, IsHalf e v ∧ u = r + k • v) ∧
    (∀ k : ℕ, 0 < k → ∃ R : Finset (WO S T), ∀ u ∈ lat0 S T, IsHalf (cA D e) u →
      ∃ r ∈ R, ∃ v ∈ lat0 S T, IsHalf (cA D e) v ∧ u = r + k • v) := by
  have he' := GlobalTheory.SplitScalar.isSplitIdem_conj he
  have hcc := GlobalTheory.DualPairCheck.cA_cA (D := D) e
  have hS := GlobalTheory.PlaceModel.isSelfDualC_latFrame S
  have hT := GlobalTheory.PlaceModel.isSelfDualC_latFrame T
  have hdual := (GlobalTheory.LatVac.latO_selfDual_approx_sign D ψ S T _ _ hψ hS hT).1
  have hfin := GlobalTheory.LatFinMod.latO_finite_mod D S T _ _ hS.1.fg hT.1.fg (fun _ => True)
  rw [GlobalTheory.PlaceModel.coe_latFrame, GlobalTheory.PlaceModel.coe_latFrame] at hdual hfin
  have hst : ∀ {a : AE D}, a * a = a → ∀ u ∈ lat0 S T, a • u ∈ lat0 S T := fun ha =>
    GlobalTheory.SplitScalar.idem_smul_mem ha
  have key : ∀ {a : AE D}, a * a = a → ∀ k : ℕ, 0 < k → ∃ R : Finset (WO S T), ∀ u ∈ lat0 S T, IsHalf a u →
      ∃ r ∈ R, ∃ v ∈ lat0 S T, IsHalf a v ∧ u = r + k • v := fun {a} ha k hk => by
    obtain ⟨R, hR, h⟩ := hfin k hk
    refine ⟨(hR.image fun r => a • r).toFinset, fun u hu hu' => ?_⟩
    obtain ⟨r, hr, w, hw, h'⟩ := h u hu
    refine ⟨_, (Set.Finite.mem_toFinset _).2 ⟨r, hr, rfl⟩, a • w, hst ha w hw, GlobalTheory.SplitScalar.isHalf_smul ha w, ?_⟩
    rw [← (GlobalTheory.SplitScalar.isHalf_iff _ _).1 hu', h', smul_add, smul_comm a k w]
  refine ⟨hst he.1, fun x hx _ y hy _ => (hdual x (GlobalTheory.SplitScalar.latO_fin hx)).1 hx y hy, fun y hy h => ?_,
    fun x hx h => ?_, key he.1, key he'.1⟩
  · by_contra hn
    obtain ⟨l, hl, hl', hne⟩ := GlobalTheory.SplitScalar.exists_dual_half he' hdual (by rw [hcc]; exact hst he.1) hy hn
    exact hne (h l hl (by rwa [hcc] at hl'))
  · by_contra hn
    obtain ⟨l, hl, hl', hne⟩ := GlobalTheory.SplitScalar.exists_dual_half he hdual (hst he'.1) hx hn
    exact GlobalTheory.SplitScalar.psi_skew_ne hne (h l hl hl')
end GlobalTheory.DownLift.SplitGen
