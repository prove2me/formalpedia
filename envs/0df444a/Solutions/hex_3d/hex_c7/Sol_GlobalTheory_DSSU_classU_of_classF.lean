-- Prove2me | solution 1 for GlobalTheory.DSSU.classU_of_classF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:59:27.069253+00:00
-- url     : https://prove2.me/submissions/3f47aa96-3f7e-47f2-b1e0-3e63ed48a6ee

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_8f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermuteStatement
import Definitions.hex_c4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignKeyTrueLtFalse
import Definitions.hex_7c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqIntIrrPerm
import Definitions.hex_63.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupStructuresPermConjInvariant
import Definitions.hex_45.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationUnitaryOfFull
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_ba.hex_78.Thm_GlobalTheory_DSId_PermK_permKType
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_Dec_PermGroup_permGroup
import Theorems.hex_2e.hex_e6.Thm_GlobalTheory_SignRenumber_block_renumbering
import Theorems.hex_94.hex_24.Thm_GlobalTheory_T_harish_chandra_permute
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.DSSU
namespace GlobalTheory.DSSU
theorem _root_.solution : ∀ n : ℕ, (∀ ε : Fin n → Bool, ClassF ε) → ClassU n := by
  intro n hF
  unfold ClassF at hF
  choose F hP hC hE using hF
  obtain ⟨std, t, ht, hst, hren⟩ := GlobalTheory.SignRenumber.block_renumbering n
  have e1a : ∀ (ε : Fin n → Bool) (x : Fin n), std ε (t ε x) = ε x := fun ε x => congrFun (ht ε).1 x
  have hmono : ∀ (ε : Fin n → Bool) (a b : Fin n), a < b → std ε (t ε a) = std ε (t ε b) → t ε a < t ε b := by
    intro ε a b hab h
    rw [e1a, e1a] at h
    exact (ht ε).2 a b hab h
  refine ⟨fun ε lam => (F (std ε)).H (lam ∘ (t ε).symm), fun ε lam => inferInstance, fun ε lam => inferInstance,
    fun ε lam g => (F (std ε)).π (lam ∘ (t ε).symm) (g.submatrix (t ε).symm (t ε).symm), ?_, ?_⟩
  · intro ε lam hlam
    have hpar : IsParU (lam ∘ (t ε).symm) :=
      ⟨hlam.1.injective.comp (t ε).symm.injective, fun a => hlam.2 _⟩
    have e2 : (lam ∘ (t ε).symm) ∘ (t ε) = lam := by funext a; simp
    have h1 := GlobalTheory.T.harish_chandra_permute n (std ε) _ ((F (std ε)).π (lam ∘ (t ε).symm)) (lam ∘ (t ε).symm) (t ε)
      (hmono ε) (by rw [e2]; exact hlam.1) (hP _ _ hpar)
    rw [(ht ε).1, e2] at h1
    exact h1
  · intro ε H' _ _ σ' hσ
    let σ₀ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H') := fun g => σ' (g.submatrix (t ε) (t ε))
    have hσ₀ : IsSqIntIrr (std ε) σ₀ := by
      rw [(GlobalTheory.DSId.PermK.permKType n (std ε) (t ε) H' σ₀ (hmono ε)).2.2.2.1]
      have e3 : (fun g : Matrix (Fin n) (Fin n) ℂ => σ₀ (g.submatrix (t ε).symm (t ε).symm)) = σ' := by
        funext g
        simp only [σ₀, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
      rw [(ht ε).1, e3]
      exact hσ
    obtain ⟨lam₀, hpar₀, T, hT⟩ := hE (std ε) H' σ₀ hσ₀
    obtain ⟨w, s, hw, hanti, hs⟩ := hren ε (lam₀ ∘ t ε) (hpar₀.1.comp (t ε).injective)
    refine ⟨s, ((lam₀ ∘ t ε) ∘ w) ∘ s, ⟨hanti, fun a => hpar₀.2 _⟩, hs, ?_⟩
    have hstd : std (ε ∘ s) = std ε := (hst ε s).1
    have htt : t (ε ∘ s) = s.trans (t ε) := Equiv.ext ((hst ε s).2 hs)
    show UEquiv (ε ∘ s) (fun g => σ' (g.submatrix s.symm s.symm))
      (fun g => (F (std (ε ∘ s))).π ((((lam₀ ∘ t ε) ∘ w) ∘ s) ∘ (t (ε ∘ s)).symm)
        (g.submatrix (t (ε ∘ s)).symm (t (ε ∘ s)).symm))
    rw [htt, hstd]
    have hconj : ConjK (std ε) lam₀ ((((lam₀ ∘ t ε) ∘ w) ∘ s) ∘ (s.trans (t ε)).symm) := by
      refine ⟨(t ε).symm.trans (w.trans (t ε)), ?_, ?_⟩
      · intro a
        simp only [Equiv.trans_apply]
        rw [e1a, hw, ← e1a ε ((t ε).symm a), Equiv.apply_symm_apply]
      · funext a
        simp [Equiv.symm_trans_apply]
    obtain ⟨T2, hT2⟩ := hC (std ε) lam₀ _ hpar₀ hconj
    refine ⟨T.trans T2, ?_⟩
    intro g hg v
    have hcomp : std ε ∘ (s.trans (t ε)) = ε ∘ s := by
      funext a; simp [Equiv.trans_apply, e1a]
    have hh : g.submatrix (s.trans (t ε)).symm (s.trans (t ε)).symm ∈ UJset (std ε) :=
      (((GlobalTheory.Dec.PermGroup.permGroup n (std ε) (s.trans (t ε))).1 g).1).mp (by rw [hcomp]; exact hg)
    have hσh : σ₀ (g.submatrix (s.trans (t ε)).symm (s.trans (t ε)).symm) = σ' (g.submatrix s.symm s.symm) := by
      show σ' ((g.submatrix _ _).submatrix (t ε) (t ε)) = _
      rw [Matrix.submatrix_submatrix]
      congr 2 <;> funext a <;> simp [Equiv.symm_trans_apply]
    simp only [LinearIsometryEquiv.trans_apply]
    rw [← hσh, hT _ hh, hT2 _ hh]
end GlobalTheory.DSSU
