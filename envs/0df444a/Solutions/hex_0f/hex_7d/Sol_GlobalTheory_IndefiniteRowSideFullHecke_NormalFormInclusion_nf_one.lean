-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.NormalFormInclusion.nf_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:29:23.830023+00:00
-- url     : https://prove2.me/submissions/c546f420-f0cd-478c-b939-89681d47608a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.NormalFormInclusion
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {R : Ranks}
namespace GlobalTheory.IndefiniteRowSideFullHecke.NormalFormInclusion
theorem _root_.solution (Pr : Primes X) (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) (hP : P ∉ Pr.vGs) : NF Pr j P (1 : AutY X R j) := by
  classical
  refine ⟨fun _ => 0, 0, fun _ => ⟨by simp, le_rfl⟩, zero_mem _, ?_⟩
  have hL : ∀ y, y ∈ lamYat (Pr := Pr) (R := R) j P ↔ ∀ l, IntAt P (y l) := by
    intro y
    unfold lamYat LocE.lamY LocE.sclLat stdAt
    rw [if_neg hP, Submodule.mem_comap, mem_localization_standardLattice]
    refine forall_congr' fun l => ?_
    simp [LocE.scE]
  have hg : gmap (1 : AutY X R j) (lamYat (Pr := Pr) (R := R) j P) = lamYat (Pr := Pr) (R := R) j P := by
    ext y
    simp [gmap, Submodule.mem_map]
  have h0 : IntAt P (0 : X.E) := by simpa using IntAt.coe P 0
  have hc : ∀ (s : Fin (cOf R j) → X.E) (l : Fin (R.N j + cOf R j)),
      (Fintype.linearCombination X.E (nfVec (qOf P) (R.N j) (cOf R j) (fun _ => 0) (0 : Sp X.E (R.N j))) s) l =
        if h : R.N j ≤ l.1 then s ⟨l.1 - R.N j, by have := l.2; omega⟩ else 0 := by
    intro s l
    rw [Fintype.linearCombination_apply, Finset.sum_apply]
    simp only [nfVec, zpow_zero, one_smul, map_zero, ite_self, add_zero, Pi.smul_apply, Loc.eN, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨l.1 - R.N j, by have := l.2; omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg]
        intro e
        exact hb (Fin.ext (by simp; omega))
      · simp
    · exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
  have hx : ∀ (x : Sp X.E (R.N j)) (l : Fin (R.N j + cOf R j)),
      Loc.inX X.E (R.N j) (cOf R j) x l = if h : l.1 < R.N j then x ⟨l.1, h⟩ else 0 := by
    intro x l
    unfold Loc.inX
    rw [LinearMap.pi_apply]
    split_ifs <;> simp
  rw [hg]
  apply le_antisymm
  · intro y hy
    rw [hL] at hy
    refine Submodule.mem_sup.2 ⟨Loc.inX X.E (R.N j) (cOf R j) (fun i => y (Fin.castAdd _ i)), ⟨_, ?_, rfl⟩,
      Fintype.linearCombination X.E (nfVec (qOf P) (R.N j) (cOf R j) (fun _ => 0) (0 : Sp X.E (R.N j))) (fun i => y (Fin.natAdd _ i)),
      ⟨_, ?_, rfl⟩, ?_⟩
    · exact (mem_localization_standardLattice P _).2 fun i => hy _
    · exact (mem_localization_standardLattice P _).2 fun i => hy _
    · funext l
      rw [Pi.add_apply, hx, hc]
      by_cases h : l.1 < R.N j
      · rw [dif_pos h, dif_neg (by omega), add_zero]
        rfl
      · rw [dif_neg h, dif_pos (by omega), zero_add]
        congr 1
        exact Fin.ext (by simp; omega)
  · refine sup_le ?_ ?_
    · rintro _ ⟨x, hx', rfl⟩
      rw [hL]
      intro l
      have := (mem_localization_standardLattice P _).1 hx'
      rw [LinearMap.restrictScalars_apply, hx]
      split_ifs
      · exact this _
      · exact h0
    · rintro _ ⟨s, hs, rfl⟩
      rw [hL]
      intro l
      have := (mem_localization_standardLattice P _).1 hs
      rw [LinearMap.restrictScalars_apply, hc]
      split_ifs
      · exact this _
      · exact h0
end GlobalTheory.IndefiniteRowSideFullHecke.NormalFormInclusion
