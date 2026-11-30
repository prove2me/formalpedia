-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.triv_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:05:19.663434+00:00
-- url     : https://prove2.me/submissions/74adcf75-92c3-4707-bc19-6a93f62dd807

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Theorems.hex_c4.hex_9e.Thm_Formalism_MainNotions_Gaps_T0_up_trivDat
import Theorems.hex_f2.hex_0d.Thm_Formalism_MainNotions_Gaps_T0_subsingleton_quot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ef.hex_39.Thm_Formalism_LatticeIndexTer_latFinite
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution (X : PJ D B P j) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T e : ℕ)
    (la : HeightOneSpectrum (𝓞 B.KO)) (ϖ : X.Ol la) (hϖ : Irreducible ϖ)
    (hL : InLat X ka la S wL wF T) (hle : ThW X S ka wL wF T la ≤ MW X ka la) :
    (trivDat X S ka wL wF T la ϖ).Ok S wL wF T e := by
  refine ⟨hL, ⟨?_, hϖ, hϖ⟩, fun z => z.elim, ?_, ?_, ?_⟩
  · exact IsBaseChange.ofEquiv (LinearEquiv.refl (X.Kl la) ↥(WL X ka la))
  · unfold LocDat.InRes
    rw [up_trivDat, up_trivDat]
    dsimp (config := {instances := true}) only [trivDat]
    have hspan : Submodule.span (X.Kl la)
        (((⊥ : Submodule (X.Ol la) ↥(WL X ka la)) ⊔ ThW X S ka wL wF T la :
          Submodule (X.Ol la) ↥(WL X ka la)) : Set ↥(WL X ka la)) = ⊤ := by
      rw [bot_sup_eq]; exact hL.2.2
    refine ⟨?_, fun i => i.elim0, fun i => i.elim0, ?_, ?_, fun _ _ i => i.elim0, one_ne_zero,
      one_ne_zero, ?_, ?_, bot_le, hle, le_rfl, ?_, ?_, ?_, le_rfl, le_rfl, ?_⟩
    · rw [bot_sup_eq]
    · rw [hspan]; exact le_top
    · rw [LinearMap.ker_zero, top_sup_eq]
    · simp
    · refine inf_le_left.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (MW X ka la).smul_mem _ hx
    · intro x; simp
    · rw [LinearMap.ker_zero]; simp
    · exact Subsingleton.elim _ _
    · exact Formalism.LatticeIndexTer.latFinite _ (X.Kl la) _ _ _ hL.1 hL.2
  · refine ⟨fun z => z.elim, fun z => z.elim, fun z => z.elim, fun z => z.elim, fun z => z.elim,
      fun z => z.elim, fun z => z.elim, ?_⟩
    dsimp (config := {instances := true}) only [trivDat]
    have := subsingleton_quot
      ((⊥ : Submodule (X.Ol la) PUnit).comap (⊥ : Submodule (X.Ol la) PUnit).subtype)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · unfold LocDat.InLead
    dsimp (config := {instances := true}) only [trivDat]
    refine ⟨rfl, Subsingleton.elim _ _, fun _ => le_rfl, fun _ => Subsingleton.elim _ _,
      fun _ y => ⟨0, Subsingleton.elim _ _⟩, fun α => α.elim, fun α => α.elim,
      linearIndependent_empty_type, Subsingleton.elim _ _, rfl, ?_⟩
    rw [Nat.cast_zero, Module.length_eq_zero_iff]
    exact subsingleton_quot _
end Formalism.MainNotions.Gaps.T0
