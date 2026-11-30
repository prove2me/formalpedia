-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.prvB1_of_D7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:24:33.048862+00:00
-- url     : https://prove2.me/submissions/968f594d-5432-4337-afa4-4240fe614cb7

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Theorems.hex_06.hex_6c.Thm_Formalism_MainNotions_LemmaBAlt_app_lt
import Theorems.hex_aa.hex_f4.Thm_Formalism_MainNotions_LemmaBAlt_app_ge
import Theorems.hex_31.hex_1c.Thm_Formalism_MainNotions_LemmaBAlt_hstrip_append
import Theorems.hex_80.hex_fa.Thm_Formalism_MainNotions_LemmaBAlt_antitone_append
import Theorems.hex_5c.hex_a3.Thm_Formalism_MainNotions_LemmaBAlt_antitone_of_append
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) : RotatedSumBound D := by
  intro N r K _ _ LL B _ nu ka
  constructor
  · rintro ⟨P, hP⟩
    have hstep : ∀ i : Fin N, ∃ b' b'' : ℕ, b' + b'' = B i ∧
        (if LL.vec i then HStrip (nu i.castSucc) (nu i.succ) b' else HStrip (nu i.succ) (nu i.castSucc) b') ∧
        (if LL.vec i then HStrip (ka i.castSucc) (ka i.succ) b'' else HStrip (ka i.succ) (ka i.castSucc) b'') ∧
        CondC LL nu ka i := by
      intro i
      have := P.step i
      rw [hP] at this
      unfold CondC
      by_cases hv : LL.vec i
      · simp only [hv, if_true] at this ⊢
        exact (hstrip_append _ _ _ _ _).1 this
      · simp only [hv, if_false, Bool.false_eq_true] at this ⊢
        exact (hstrip_append _ _ _ _ _).1 this
    choose b' b'' h1 h2 h3 h4 using hstep
    have hdom : ∀ i, Antitone (nu i) ∧ Antitone (ka i) := fun i => by
      have := P.dom i
      rw [hP] at this
      exact antitone_of_append _ _ this
    have hz := P.zero
    rw [hP] at hz
    refine ⟨b', b'', h1, ⟨⟨nu, ?_, fun i => (hdom i).1, h2⟩, rfl⟩, ⟨⟨ka, ?_, fun i => (hdom i).2, h3⟩, rfl⟩, h4⟩
    · funext a
      have := congrFun hz (Fin.castAdd K a)
      simpa [joinPT] using this
    · funext a
      have := congrFun hz (Fin.natAdd r a)
      simpa [joinPT] using this
  · rintro ⟨b', b'', hb, ⟨P1, rfl⟩, ⟨P2, rfl⟩, hC⟩
    have hmid : ∀ i : Fin (N + 1), P2.mu i 0 ≤ P1.mu i (lastIdx r) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [P1.zero, P2.zero]; simp
      · have c := hC j
        have s1 := P1.step j
        have s2 := P2.step j
        unfold CondC at c
        by_cases hv : LL.vec j
        · simp only [hv, if_true] at c s1 s2
          exact c.trans (s1.1 _)
        · simp only [hv, if_false, Bool.false_eq_true] at c s1 s2
          exact (s2.1 _).trans c
    refine ⟨⟨joinPT P1.mu P2.mu, ?_, ?_, ?_⟩, rfl⟩
    · funext x
      simp only [joinPT, P1.zero, P2.zero]
      by_cases hx : x.val < r
      · rw [app_lt _ _ _ hx]; rfl
      · rw [app_ge _ _ _ (by omega)]; rfl
    · intro i
      exact antitone_append _ _ (P1.dom i) (P2.dom i) (hmid i)
    · intro i
      have c := hC i
      have s1 := P1.step i
      have s2 := P2.step i
      unfold CondC at c
      by_cases hv : LL.vec i
      · simp only [hv, if_true] at c s1 s2 ⊢
        exact (hstrip_append _ _ _ _ _).2 ⟨_, _, hb i, s1, s2, c⟩
      · simp only [hv, if_false, Bool.false_eq_true] at c s1 s2 ⊢
        exact (hstrip_append _ _ _ _ _).2 ⟨_, _, hb i, s1, s2, c⟩
end Formalism.MainNotions.LemmaBAlt
