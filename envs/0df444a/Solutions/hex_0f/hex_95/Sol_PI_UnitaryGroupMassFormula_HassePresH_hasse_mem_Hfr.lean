-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HassePresH.hasse_mem_Hfr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:45:10.615412+00:00
-- url     : https://prove2.me/submissions/e6afb82c-7144-4837-9771-8897f06cd25a

import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_55.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseDerivativeFiltration_HasseMemHfr
import Theorems.hex_82.hex_be.Thm_PI_UnitaryGroupMassFormula_HassePresH_hasse_frac_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_frac_pow_mul
import Theorems.hex_32.hex_50.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_mem_Vw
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HassePresH
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
  (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace PI.UnitaryGroupMassFormula.HassePresH
theorem _root_.solution (u : WeightFamilies.Wt D j) (β : Idx D j N →₀ ℕ) :
    ∀ y : Lw X la w, y ∈ Hfr X la w u → hasse X la w β y ∈ Hfr X la w u := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
  intro y hy
  obtain ⟨k, g, hg, rfl⟩ := (mem_Hfr X la w).mp hy
  have hG : sec X la w 0 ^ 1 * g ∈ Vw X la N (addL u wL (k + 1)) := sec_pow_mul_mem X la w 0 u k 1 hg
  have hs : sec X la w 0 ^ (k + 1) ∈ Vw X la N (addL (wt0 D j) wL (k + 1)) := by
    rw [pow_succ, Nat.add_comm k 1]
    exact sec_pow_mul_mem X la w 0 (wt0 D j) 1 k (by rw [add_zero_weight_one_eq]; exact sec_mem_Vw X la w 0)
  have E := hasse_frac_eq X la w β (k + 1) (sec X la w 0 ^ 1 * g) (frac X la w k g)
    (frac_pow_mul X la w k 1 g).symm
  refine (congrArg (fun z : Lw X la w => z ∈ Hfr X la w u) E).mpr ?_
  refine Submodule.sub_mem _ (frac_mem_Hfr X la w (hasseRp_mem_Vw X la hG β))
    (Submodule.sum_mem _ fun q hq => ?_)
  obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
  rw [mem_antidiagonal] at hq
  have h1 : q.1 ≠ 0 := by
    intro h0
    exact hne (Prod.ext h0 (by rw [← hq, h0, zero_add]))
  have hlt : q.2 < β := by
    refine lt_of_le_of_ne (le_add_self.trans_eq hq) fun e => h1 ?_
    rw [e] at hq
    simpa using hq
  have hm := mul_mem_Hfr X la w (frac_mem_Hfr X la w (hasseRp_mem_Vw X la hs q.1)) (ih q.2 hlt _ hy)
  exact (congrArg (Hfr X la w) (zero_weight_add u)).le hm
end PI.UnitaryGroupMassFormula.HassePresH
