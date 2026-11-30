-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.restMemC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:21:10.69855+00:00
-- url     : https://prove2.me/submissions/f58c6042-0ecf-4f6f-9632-413f30a98bdd

import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
import Definitions.hex_15.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_M0LeBwOfIsW
import Theorems.hex_55.hex_c6.Thm_Formalism_MainNotions_SelectionLemmas_Pf_m0_le_Bw_of_isW
import Theorems.hex_b9.hex_01.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_degAt_ext
import Theorems.hex_ab.hex_cd.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_restr_late
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d8.hex_fc.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_Pol_mul
import Theorems.hex_bb.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_mem
import Theorems.hex_e9.hex_3c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_strictMono
import Theorems.hex_21.hex_28.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_surj
import Theorems.hex_92.hex_fa.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_standard_polynomial_mem_bounds
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2c.hex_86.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_dict_w
import Theorems.hex_24.hex_2f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_dict_wE
import Theorems.hex_d1.hex_36.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_fr_prev_lt
import Theorems.hex_6c.hex_49.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_frp_mem
import Theorems.hex_db.hex_3d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_disc_power_monomial
import Theorems.hex_ae.hex_d3.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_mul
import Theorems.hex_16.hex_d7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_disc_power_monomial_degree_at_w
import Theorems.hex_d9.hex_02.Thm_Formalism_MainNotions_SelectionLemmas_Pf_disc_power_monomial_degree_off
import Theorems.hex_22.hex_cb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_exists_path_decomposition
import Theorems.hex_5d.hex_dc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_k_fr_mem_letters
import Theorems.hex_00.hex_b1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_k_r_le_segN
import Theorems.hex_06.hex_41.Thm_Formalism_MainNotions_SelectionLemmas_Pf_kfr_le
import Theorems.hex_87.hex_9a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_Pol_of_degAt
import Theorems.hex_69.hex_a8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_dMu_off
import Theorems.hex_f1.hex_0f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_dMu_tau
import Theorems.hex_62.hex_8d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_degAt_Mu
import Theorems.hex_2c.hex_51.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_isSt_Ican
import Theorems.hex_e3.hex_eb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_late
import Theorems.hex_de.hex_b7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_nmEmb_Pol
import Theorems.hex_97.hex_a4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_plEmb_Pol
import Theorems.hex_dd.hex_7b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_plHyp_of
import Theorems.hex_14.hex_b9.Thm_Formalism_MainNotions_SelectionLemmas_Pf_segE_eq_fr_iff
import Theorems.hex_c5.hex_2d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_segE_lt_fr_iff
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) : RestMemC 1088 := by
  intro p n' r K _ _ _ X O _ _ _ S hX hLa hk j b hb q
  classical
  have : Fact p.Prime := ⟨hX.prime⟩
  have hV := hX.valid
  have hr : 0 < r := NeZero.pos r
  have hA3 : Formalism.MainNotions.CovariantDegrees.DefiniteRankOne D := hAdm.2.2.2.2.2.2.2.2.1
  obtain ⟨dd, b', b'', P, P1, P2, hPμ, h1, h2, hsum, hC, hPATH, hGood, hSt, hu, hd⟩ := exists_path_decomposition D hAdm hX j b q
  have H := plHyp_of X p K hX j _ _ dd hPATH
  have hI' : IsSt P1.mu (Ican P1.mu) := by rw [h1]; exact mem_isSt_Ican H
  have hI'' : IsSt P2.mu q.1.2.1 := by rw [h2]; exact hSt
  have u1 := (standard_polynomial_mem_bounds (segLL X.F j) b' (fun th M => (hA3 p O S _ r (segLL X.F j) b' th M).1) P1 _ hI').1
  have u2 := (standard_polynomial_mem_bounds (segLL X.F j) b'' (fun th M => (hA3 p O S _ K (segLL X.F j) b'' th M).1) P2 _ hI'').1
  rw [h1] at u1
  rw [h2] at u2
  have hA : X.memA p K O j b q.1 ∈ Pol O r (fun x => X.discPowerMonomialDegree p K j b x + X.memdMu j q.1.2.2 x +
      Function.extend (segE X.F j) b' 0 x) :=
    mem_Pol_of_degAt fun x => degAt_mul (degAt_mul (degAt_disc_power_monomial O j b x) (mem_degAt_Mu O j _ x))
      (mem_degAt_ext j u1 x)
  have hG : X.memG K O j q.1 ∈ Pol O K (Function.extend (segE X.F j) b'' 0) :=
    mem_Pol_of_degAt fun x => mem_degAt_ext j u2 x
  have hprod := hom_Pol_mul O (plEmb_Pol r K hA) (nmEmb_Pol r K hG)
  have hprev := TE.fr_prev_lt hV j
  have heq : ((fun x => X.discPowerMonomialDegree p K j b x + X.memdMu j q.1.2.2 x + Function.extend (segE X.F j) b' 0 x) +
      Function.extend (segE X.F j) b'' 0) = b := by
    funext x
    simp only [Pi.add_apply]
    by_cases hx : x ∈ X.F.letters j
    · obtain ⟨i, rfl⟩ := segE_surj X.F j hx
      rw [(segE_strictMono X.F j).injective.extend_apply, (segE_strictMono X.F j).injective.extend_apply]
      have hs := hsum i
      have hrN := k_r_le_segN X.F hV hr j
      have hil := i.isLt
      by_cases hi1 : i.val < r
      ·
        have hxW := TE.dict_wE hV i hi1
        have hW : X.F.IsW j (segE X.F j i) := (TE.dict_w hV i).mpr hi1
        have hle : segE X.F j i ≤ X.F.fr (j - 1) (r - 1) := hW
        have hlt : segE X.F j i < X.F.fr j 0 := by omega
        have hdd := hPATH.degs i hlt
        unfold Dat.Bdeg at hdd
        rw [if_pos hW] at hdd
        have hm0 := m0_le_Bw_of_isW hX hLa hk j b hb.2.2 _ hx hW
        have hBw := hb.2.1 _ hx hW
        have e1 : X.discPowerMonomialDegree p K j b (segE X.F j i) = X.m0 K +
            ((b (segE X.F j i) : ℤ) - X.Bw p K j (segE X.F j i)).toNat := by
          have := disc_power_monomial_degree_at_w hX j b (⟨i.val, hi1⟩ : Fin r)
          simp only [] at this
          rw [← hxW] at this
          exact this
        have e2 : X.memdMu j q.1.2.2 (segE X.F j i) = 0 := mem_dMu_off j _ _ fun a => by
          have := kfr_le X.F hV j (Nat.zero_le a.val) a.isLt
          omega
        rw [e1, e2]
        omega
      · have hnW : ¬ X.F.IsW j (segE X.F j i) := fun h => hi1 ((TE.dict_w hV i).mp h)
        have hgt : X.F.fr (j - 1) (r - 1) < segE X.F j i := not_le.mp hnW
        have hlate : segE X.F j i ∈ X.toLate j := (mem_late X j _).mpr ⟨hx, hnW⟩
        have e1 : X.discPowerMonomialDegree p K j b (segE X.F j i) = 0 := disc_power_monomial_degree_off j b _ fun a => by
          have := kfr_le X.F hV (j - 1) (by have := a.isLt; omega : a.val ≤ r - 1) (by omega)
          omega
        by_cases hi2 : i.val < segN X.F j - r
        · have hlt := (segE_lt_fr_iff X.F hV hr j i).mpr hi2
          have hdd := hPATH.degs i hlt
          unfold Dat.Bdeg at hdd
          rw [if_neg hnW, mem_restr_late j b _ hlate] at hdd
          have e2 : X.memdMu j q.1.2.2 (segE X.F j i) = 0 := mem_dMu_off j _ _ fun a => by
            have := kfr_le X.F hV j (Nat.zero_le a.val) a.isLt
            omega
          rw [e1, e2]
          omega
        · have ht : i.val - (segN X.F j - r) < r := by omega
          have hseg : segE X.F j i = X.F.fr j (i.val - (segN X.F j - r)) :=
            (segE_eq_fr_iff X.F hV j i ht).mpr (by omega)
          have hdi := hd i ⟨i.val - (segN X.F j - r), ht⟩ hseg
          have e2 := mem_dMu_tau hX j q.1.2.2 (⟨i.val - (segN X.F j - r), ht⟩ : Fin r)
          simp only [] at e2 hdi
          rw [← hseg] at e2 hdi
          rw [mem_restr_late j b _ hlate] at hdi
          rw [e1, e2]
          omega
    · have hne : ¬ ∃ a, segE X.F j a = x := by
        rintro ⟨i, rfl⟩
        exact hx (segE_mem X.F j i)
      rw [Function.extend_apply' _ _ _ hne, Function.extend_apply' _ _ _ hne, hb.1 x hx,
        disc_power_monomial_degree_off j b x fun a h => hx (h ▸ TE.frp_mem hV j a.val a.isLt),
        mem_dMu_off j _ x fun a h => hx (h ▸ k_fr_mem_letters X.F hV j a.isLt)]
      rfl
  rw [heq] at hprod
  exact hprod
end Formalism.MainNotions.SelectionLemmas.Pf
