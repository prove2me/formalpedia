-- Prove2me | Definitions.hex_4a.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ZeroOfMultideg
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ZeroOfMultideg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T06:21:45.188293+00:00
-- url     : https://prove2.me/theorems/4a8e5ba1-7904-594d-aaa5-794cb2018732
-- title:
--   Zero Of Multideg
-- statement:
--   Definitions and structural lemmas for Zero Of Multideg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ZeroOfMultideg.lean

import Definitions.hex_ac.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SumMulLe
import Theorems.hex_1a.hex_9e.Thm_Formalism_CountingSumsFrames_RoomIProof_core
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_ee.hex_b2.Thm_Formalism_G0_DetDividesP_sum_split
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ef.hex_dd.Thm_Formalism_MainNotions_ColumnSystems_Pf_PreSys_dgQ
import Theorems.hex_fe.hex_28.Thm_Formalism_MainNotions_ColumnSystems_Pf_PreSys_dgY
import Theorems.hex_65.hex_52.Thm_Formalism_MainNotions_ColumnSystems_Pf_PreSys_fprod
import Theorems.hex_e4.hex_9c.Thm_Formalism_MainNotions_ColumnSystems_Pf_PreSys_ident
import Theorems.hex_79.hex_e1.Thm_Formalism_MainNotions_ColumnSystems_Pf_PreSys_sgMd
import Theorems.hex_11.hex_e0.Thm_Formalism_MainNotions_ColumnSystems_Pf_PreSys_sgNd
import Theorems.hex_c3.hex_d6.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_pol_pow
import Theorems.hex_ef.hex_68.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_pol_prod
import Theorems.hex_71.hex_62.Thm_Formalism_MainNotions_ColumnSystems_Pf_cthL_apply
import Theorems.hex_86.hex_d5.Thm_Formalism_MainNotions_ColumnSystems_Pf_glIntPow
import Theorems.hex_60.hex_06.Thm_Formalism_MainNotions_ColumnSystems_Pf_glIntProd
import Theorems.hex_b8.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_hom_total
import Theorems.hex_c3.hex_3f.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iffW
import Theorems.hex_e4.hex_92.Thm_Formalism_MainNotions_ColumnSystems_Pf_sum_mul_le
import Theorems.hex_ad.hex_b8.Thm_Formalism_MainNotions_ColumnSystems_Pf_sum_split
import Theorems.hex_5b.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_factor
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b8.hex_cc.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_deg__0e378f7641b0
import Theorems.hex_99.hex_ec.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_ord__7cfe9d2ec720
import Theorems.hex_3a.hex_04.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_prod___88e41f96b8a0
import Theorems.hex_dc.hex_29.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_sum___8d5d578dba47
import Theorems.hex_07.hex_5e.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_sym__6e28d957ff19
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.ColumnSystems.Pf.cthL_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
section Glue
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {mm : ℝ} {n : ℕ} {β : GlobalTheory X}
  {L : LvDat C0 CE1 CE2 (mm + (n : ℝ) * ka1 X) X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)} {Std : MonH X}
theorem zero_of_multideg {l : X.TT × Bool} {M : MonH X} (h : multideg M l = 0) (c : Fin (X.m + 1)) : M (l, c) = 0 :=
  (Finset.sum_eq_zero_iff.1 h) c (Finset.mem_univ c)
theorem PreSys.core (D : Formalism.BasicNotions.D7) [CharZero (KK O)]
    (P : PreSys C0 CE1 CE2 X O w (mm + (n : ℝ) * ka1 X) β L G Std)
    (hT : TCoreBody C0 Cde CE1 CE2 X O mm n β L Std) (hG0 : ∀ j, G j ≠ 0)
    (hGY : ∀ j k, G j ∈ YCond (KK O) (r := X.m) (L.LL j) ((BDk C0 CE1 CE2 (mm + (n : ℝ) * ka1 X) X β j).T.J k)
      ((BDk C0 CE1 CE2 (mm + (n : ℝ) * ka1 X) X β j).T.thr k))
    (hcov : ∀ j, ∑ i, (if (L.LL j).vec i then 0 else 1) ≤ X.N1)
    (u : P.κ → ℕ) (hu : ∀ a, u a ≤ P.mult a) (M : MonH X) (e : ℕ) (he1 : 1 ≤ e) (hsum : ∑ a, u a ≤ e) (hen : e < n)
    (hdeg : ∀ l, multideg M l = ∑ a, u a * P.dg a l) (hnd : ndM X M ≤ ∑ a, u a * P.od a + e) :
    P.sgR * (∏ a, P.sg a ^ (P.mult a - u a)) * monomial M 1 ∈
      SSe C0 Cde CE1 CE2 X O mm n (ordFam C0 CE1 CE2 X β) e := by
  classical
  set uC : ∀ j, P.ιC j → ℕ := fun j a => u (Sum.inl ⟨j, a⟩) with huCdef
  set uH : ∀ j, Fin (BDk C0 CE1 CE2 (mm + (n : ℝ) * ka1 X) X β j).T.t → ℕ := fun j i => u (Sum.inr (Sum.inl ⟨j, i⟩)) with huHdef
  set uM : P.ιM → ℕ := fun a => u (Sum.inr (Sum.inr a)) with huMdef
  have huC : ∀ j a, uC j a ≤ 1 := fun j a => hu (Sum.inl ⟨j, a⟩)
  have huM : ∀ a, uM a ≤ P.multM a := fun a => hu (Sum.inr (Sum.inr a))
  have hsum' : (∑ j, ∑ a, uC j a) + ((∑ j, ∑ i, uH j i) + ∑ a, uM a) ≤ e := by
    rw [← P.sum_κ u]; exact hsum
  set B : MonH X := (∑ j, ∑ a, (1 - uC j a) • P.pl j a) + ∑ a, (P.multM a - uM a) • P.aM a with hB
  set Brem : MonH X := (∑ j, ∑ a, uC j a • P.pl j a) + ∑ a, uM a • P.aM a with hBrem
  have key : P.sgR * (∏ a, P.sg a ^ (P.mult a - u a)) * monomial M 1 =
      (∏ j, L.head O j (fun i => L.lv j i - uH j i) (∏ a, P.Kc j a ^ (1 - uC j a))) * monomial (P.R + B + M) 1 := by
    rw [P.prod_κ]
    exact P.ident (fun j a => 1 - uC j a) (fun j i => L.lv j i - uH j i) (fun a => P.multM a - uM a) M
  have hSB : Std = (P.R + B) + Brem := by
    refine P.stdEq.trans ?_
    have h1 : (∑ j, ∑ a, P.pl j a) = (∑ j, ∑ a, (1 - uC j a) • P.pl j a) + ∑ j, ∑ a, uC j a • P.pl j a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← add_smul, Nat.sub_add_cancel (huC j a), one_smul]
    have h2 : (∑ a, P.multM a • P.aM a) = (∑ a, (P.multM a - uM a) • P.aM a) + ∑ a, uM a • P.aM a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← add_smul, Nat.sub_add_cancel (huM a)]
    rw [h1, h2, hB, hBrem]
    abel
  have hSv : ∀ v, Std v = (P.R + B) v + Brem v := fun v => by
    rw [← Finsupp.add_apply]; exact DFunLike.congr_fun hSB v
  have hAv : ∀ v, (P.R + B + M) v = (P.R + B) v + M v := fun v => Finsupp.add_apply _ _ v
  have hmdB : ∀ l, multideg Brem l = (∑ j, ∑ a, uC j a * multideg (P.pl j a) l) + ∑ a, uM a * multideg (P.aM a) l := by
    intro l
    have : (mdHom X l) Brem = (∑ j, ∑ a, uC j a * (mdHom X l) (P.pl j a)) + ∑ a, uM a * (mdHom X l) (P.aM a) := by
      rw [hBrem]
      simp only [map_add, map_sum, map_nsmul, smul_eq_mul]
    exact this
  rw [key]
  refine hT e he1 hen (fun j i => L.lv j i - uH j i) (fun j i => Nat.sub_le _ _)
    (fun j => ∏ a, P.Kc j a ^ (1 - uC j a)) (fun j i => ∑ a, (1 - uC j a) * P.dK j a i) ?_ ?_ ?_ ?_ (P.R + B + M) ?_ ?_ ?_ ?_ ?_
  · exact fun j => glIntProd _ _ fun a _ => glIntPow (P.KInt j a) _
  · exact fun j => chain_pol_prod (KK O) Finset.univ (fun a i => (1 - uC j a) * P.dK j a i) _
      fun a _ => chain_pol_pow (KK O) (P.KPol j a) _
  · intro j i
    rw [← P.dKsum j i]
    refine Finset.sum_le_sum fun a _ => ?_
    calc (1 - uC j a) * P.dK j a i ≤ 1 * P.dK j a i := Nat.mul_le_mul_right _ (Nat.sub_le 1 _)
      _ = P.dK j a i := one_mul _
  · intro j k
    have hprod : (∏ a, P.Kc j a ^ (1 - uC j a)) * (∏ a, P.Kc j a ^ uC j a) = G j := by
      rw [← Finset.prod_mul_distrib, ← P.Kprod j]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← pow_add, Nat.sub_add_cancel (huC j a), pow_one]
    refine ycond_factor D (L.LL j) _ _ _ (∏ a, P.Kc j a ^ uC j a) (fun i => ∑ a, uC j a * P.dK j a i)
      (chain_pol_prod (KK O) Finset.univ (fun a i => uC j a * P.dK j a i) _
        fun a _ => chain_pol_pow (KK O) (P.KPol j a) _) ?_ ?_ (X.N1 * e) ?_
    · intro h0
      apply hG0 j
      rw [← hprod, h0, mul_zero]
    · rw [hprod]; exact hGY j k
    · have hCj : ∑ a, uC j a ≤ e := by
        have h1 : ∑ a, uC j a ≤ ∑ j, ∑ a, uC j a :=
          Finset.single_le_sum (f := fun j => ∑ a, uC j a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      calc ∑ i, (if (L.LL j).vec i then 0 else ∑ a, uC j a * P.dK j a i)
          ≤ ∑ i, (if (L.LL j).vec i then 0 else 1) * ∑ a, uC j a := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hv : (L.LL j).vec i = true
            · simp [hv]
            · simp only [hv, if_false, one_mul, Bool.false_eq_true]
              refine Finset.sum_le_sum fun a _ => ?_
              calc uC j a * P.dK j a i ≤ uC j a * 1 := Nat.mul_le_mul_left _ (P.digit_le_one j a i)
                _ = uC j a := mul_one _
        _ = (∑ i, (if (L.LL j).vec i then 0 else 1)) * ∑ a, uC j a := (Finset.sum_mul _ _ _).symm
        _ ≤ X.N1 * e := Nat.mul_le_mul (hcov j) hCj
  · intro l
    calc ∑ c, (Std (l, c) - (P.R + B + M) (l, c)) ≤ ∑ c, Brem (l, c) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [hSv, hAv]; omega
      _ = multideg Brem l := rfl
      _ = (∑ j, ∑ a, uC j a * multideg (P.pl j a) l) + ∑ a, uM a * multideg (P.aM a) l := hmdB l
      _ ≤ (∑ j, ∑ a, uC j a) * X.p ^ X.G' + (∑ a, uM a) * X.p ^ X.G' := by
          refine Nat.add_le_add ?_ (sum_mul_le _ _ _ fun a => by rw [P.polM a l]; exact P.dgMQ a l)
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ => sum_mul_le _ _ _ fun a => P.plQ j a l
      _ = ((∑ j, ∑ a, uC j a) + ∑ a, uM a) * X.p ^ X.G' := (Nat.add_mul _ _ _).symm
      _ ≤ e * X.p ^ X.G' := Nat.mul_le_mul_right _ (by omega)
      _ = X.p ^ X.G' * e := Nat.mul_comm _ _
  · intro l
    calc ∑ c, ((P.R + B + M) (l, c) - Std (l, c)) ≤ ∑ c, M (l, c) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [hSv, hAv]; omega
      _ = multideg M l := rfl
      _ = ∑ a, u a * P.dg a l := hdeg l
      _ ≤ (∑ a, u a) * X.p ^ X.G' := sum_mul_le _ _ _ fun a => P.dgQ a l
      _ ≤ e * X.p ^ X.G' := Nat.mul_le_mul_right _ hsum
      _ = X.p ^ X.G' * e := Nat.mul_comm _ _
  · intro j c
    have hM0 : multideg M (topEnd X j, false) = 0 := by
      rw [hdeg]
      exact Finset.sum_eq_zero fun a _ => by rw [P.dgY a j, mul_zero]
    have hB0 : multideg Brem (topEnd X j, false) = 0 := by
      rw [hmdB]
      have h1 : (∑ j', ∑ a, uC j' a * multideg (P.pl j' a) (topEnd X j, false)) = 0 :=
        Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun a _ => by rw [P.plY j' a j, mul_zero]
      have h2 : (∑ a, uM a * multideg (P.aM a) (topEnd X j, false)) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [P.polM a, P.dgMY a j, mul_zero]
      rw [h1, h2]
    rw [hSv, hAv, zero_of_multideg hM0 c, zero_of_multideg hB0 c]
  · rw [← key]
    refine mem_Pol_iffW.2 fun l => ?_
    have h1 := hom_total (mdHom X l) P.sg (fun a => P.dg a l) (fun a => mem_Pol_iffW.1 (P.sgMd a) l)
      (mem_Pol_iffW.1 P.rigPol l) P.mult u M
    have h2 : P.dR l + ∑ a, (P.mult a - u a) * P.dg a l + (mdHom X l) M = hhDegs X.TT X.aT X.bT l := by
      have h3 : (mdHom X l) M = ∑ a, u a * P.dg a l := hdeg l
      rw [h3, add_assoc, sum_split _ _ _ hu, P.degκ l]
    rw [h2] at h1
    exact h1
  · rw [← key]
    intro m hm
    have h1 := hom_total (ndHom X) P.sg P.od P.sgNd P.rigHom P.mult u M m hm
    have h1' : ndM X m = P.oR + ∑ a, (P.mult a - u a) * P.od a + ndM X M := h1
    have h2 := sum_split P.mult u P.od hu
    have h3 := P.ordκ
    omega
def PreSys.toFacSys (D : Formalism.BasicNotions.D7) [CharZero (KK O)]
    (P : PreSys C0 CE1 CE2 X O w (mm + (n : ℝ) * ka1 X) β L G Std)
    (hStd : (monomial Std (1 : KK O) : RHH O X) = ∏ j, L.stdPoly O j)
    (hT : TCoreBody C0 Cde CE1 CE2 X O mm n β L Std) (hG0 : ∀ j, G j ≠ 0)
    (hGY : ∀ j k, G j ∈ YCond (KK O) (r := X.m) (L.LL j) ((BDk C0 CE1 CE2 (mm + (n : ℝ) * ka1 X) X β j).T.J k)
      ((BDk C0 CE1 CE2 (mm + (n : ℝ) * ka1 X) X β j).T.thr k))
    (hcov : ∀ j, ∑ i, (if (L.LL j).vec i then 0 else 1) ≤ X.N1) :
    FacSys C0 Cde CE1 CE2 X O w mm n (ordFam C0 CE1 CE2 X β)
      (symFam (KK O) X.p C0 CE1 CE2 X β (fun j => L.word O j (G j))) where
  κ := P.κ
  fin := inferInstance
  mult := P.mult
  f := P.f
  sg := P.sg
  od := P.od
  dg := P.dg
  fR := P.fR
  sgR := P.sgR
  oR := P.oR
  fac := by
    rintro (⟨j, a⟩ | ⟨j, i⟩ | a)
    · exact P.facC j a
    · exact P.facH j i
    · exact P.facM a
  sgHom := fun a m hm => P.sgNd a m hm
  liftPol := by
    rintro (⟨j, a⟩ | ⟨j, i⟩ | a)
    · exact P.liftC j a
    · exact P.liftH j i
    · exact P.liftM a
  sgPol := P.sgMd
  rigA := P.rigA
  rigLift := P.rigLift
  rigInt := P.rigInt
  clean := fun g' hg' hne => by rw [P.fprod]; exact P.clean g' hg' hne
  total := by rw [P.fprod]; exact P.total
  ordEq := P.ordκ
  symEq := P.symκ hStd
  core := fun u hu M e he1 hsum hen hdeg hnd => P.core D hT hG0 hGY hcov u hu M e he1 hsum hen hdeg hnd
end Glue
end Formalism.MainNotions.ColumnSystems.Pf


