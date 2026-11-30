-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevR.localization_quotient_separated_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:45:02.723804+00:00
-- url     : https://prove2.me/submissions/147e1ae0-3fb4-440d-a075-4df5df3541a0

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
namespace Formalism.MainNotions.UnusedSlot80.LevR
theorem _root_.solution (τ : K →ₐ[Qp] LL) (P : (K →ₐ[Qp] LL) → Submodule LL (V ⊗[Qp] BdR))
    (hP : ∀ τ' e, e ∈ P τ' → ∀ c : K, mulVdR (K := K) (BdR := BdR) (V := V) (LL := LL) c e = τ' c • e)
    (hPτ : P τ = ⊥) (F : Submodule LL (V ⊗[Qp] BdR))
    (hF : ∀ f ∈ F, ∀ c : K, mulVdR (K := K) (BdR := BdR) (V := V) (LL := LL) c f = τ c • f)
    (S : Finset (K →ₐ[Qp] LL)) :
    ∀ d f e, (∀ c : K, mulVdR (K := K) (BdR := BdR) (V := V) (LL := LL) c d = τ c • d) → f ∈ F →
      e ∈ ⨆ τ' ∈ S, P τ' → d = f + e → d ∈ F := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro d f e _ hf he hd
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at he
    rw [hd, he, add_zero]
    exact hf
  | @insert τ₁ S _ ih =>
    intro d f e hd hf he hde
    rw [Finset.iSup_insert, Submodule.mem_sup] at he
    obtain ⟨e₁, he₁, e', he', rfl⟩ := he
    by_cases h1 : τ₁ = τ
    · subst h1
      rw [hPτ, Submodule.mem_bot] at he₁
      subst he₁
      exact ih d f e' hd hf he' (by rw [hde, zero_add])
    · obtain ⟨c, hc⟩ : ∃ c, τ₁ c ≠ τ c := by
        by_contra hcon
        push Not at hcon
        exact h1 (AlgHom.ext hcon)
      set A := mulVdR (K := K) (BdR := BdR) (V := V) (LL := LL) c -
        τ₁ c • (LinearMap.id : V ⊗[Qp] BdR →ₗ[LL] V ⊗[Qp] BdR) with hA
      have hl : τ c - τ₁ c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
      have hAS : A e' ∈ ⨆ τ' ∈ S, P τ' := by
        have hle : (⨆ τ' ∈ S, P τ').map A ≤ ⨆ τ' ∈ S, P τ' := by
          simp only [Submodule.map_iSup]
          exact iSup₂_mono fun τ' _ => Submodule.map_le_iff_le_comap.mpr fun e he => by
            simp only [Submodule.mem_comap, hA, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, hP τ' e he c, ← sub_smul]
            exact (P τ').smul_mem _ he
        exact hle (Submodule.mem_map_of_mem he')
      have hAd : A d = (τ c - τ₁ c) • d := by
        simp only [hA, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hd c, sub_smul]
      have hAf : A f = (τ c - τ₁ c) • f := by
        simp only [hA, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hF f hf c,
          sub_smul]
      have hAe : A e₁ = 0 := by
        simp only [hA, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hP τ₁ e₁ he₁ c,
          sub_self]
      have key : (τ c - τ₁ c) • d = (τ c - τ₁ c) • f + A e' := by
        rw [← hAd, ← hAf, hde, map_add, map_add, hAe, zero_add]
      have hd' := ih ((τ c - τ₁ c) • d) ((τ c - τ₁ c) • f) (A e')
        (fun c' => by rw [map_smul, hd c', smul_comm]) (F.smul_mem _ hf) hAS key
      have := F.smul_mem (τ c - τ₁ c)⁻¹ hd'
      rwa [smul_smul, inv_mul_cancel₀ hl, one_smul] at this
end Formalism.MainNotions.UnusedSlot80.LevR
