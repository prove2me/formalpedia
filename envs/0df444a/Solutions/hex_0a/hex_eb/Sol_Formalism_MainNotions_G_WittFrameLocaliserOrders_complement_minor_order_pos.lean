-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.complement_minor_order_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:13:02.757143+00:00
-- url     : https://prove2.me/submissions/66c7213d-6c51-4338-a1f4-30649d393742

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_2f.hex_a6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_even
import Theorems.hex_18.hex_c7.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_xg
import Theorems.hex_ed.hex_ec.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_filtration_neg
import Theorems.hex_4a.hex_80.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_filtration_antitone
import Theorems.hex_ac.hex_96.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_filtration_prod
import Theorems.hex_57.hex_b9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_newVar_pow_mem_even_top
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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) {Fr : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r)
    {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (j : ℤ) {I : Finset (Fin k)} (hI : I ∈ II r k) :
    subst p n' O w n' r g (minorI p n' O Fr g j I) ∈ uniformiserOrderFiltration (k := k) w Fr 1 := by
  rw [II, Finset.mem_filter] at hI
  obtain ⟨_, hIc, hIi⟩ := hI
  have hfr := hV.2.2.2.2.1

  obtain ⟨c, hcI, hc⟩ : ∃ c ∈ I, c ∉ Ifirst r k := by
    by_contra hcon
    push_neg at hcon
    have : I ∩ Ifirst r k = I := Finset.inter_eq_left.2 hcon
    rw [this] at hIi
    omega
  have hc' : r ≤ c.val := by
    simpa [Ifirst] using hc
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin r, I.orderEmbOfFin hIc i0 = c := by
    have : c ∈ Set.range (I.orderEmbOfFin hIc) := by rw [Finset.range_orderEmbOfFin]; exact hcI
    exact this
  have hentry : ∀ (l i : Fin r), subst p n' O w n' r g (twRow p n' O Fr g j l.val (I.orderEmbOfFin hIc i)) ∈
      uniformiserOrderFiltration (k := k) w Fr (if r ≤ (I.orderEmbOfFin hIc i).val then 1 else 0) := by
    intro l i
    unfold twRow
    rw [map_pow, subst_xg w r hg hn _ (hfr j l.val l.2).2]
    exact newVar_pow_mem_even_top w Fr (posOf n' (Fr.fr j l.val), I.orderEmbOfFin hIc i) (hfr j l.val l.2).1
      ((posOf_even hn _).2 (hfr j l.val l.2).2) _ (pow_pos (Fact.out : p.Prime).pos _)
  have hprod : ∀ s : Equiv.Perm (Fin r),
      ∏ i : Fin r, subst p n' O w n' r g (twRow p n' O Fr g j (s i).val (I.orderEmbOfFin hIc i)) ∈
        uniformiserOrderFiltration (k := k) w Fr 1 := by
    intro s
    refine order_filtration_antitone w Fr ?_ (order_filtration_prod w Fr Finset.univ _ _ fun i _ => hentry (s i) i)
    have := Finset.single_le_sum (f := fun i : Fin r => if r ≤ (I.orderEmbOfFin hIc i).val then 1 else 0)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
    simp only [hi0, hc', if_true] at this
    exact this
  rw [minorI, dif_pos hIc, Matrix.det_apply, map_sum]
  refine sum_mem fun s _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs
  · rw [hs, one_smul, map_prod]
    exact hprod s
  · rw [hs, Units.neg_smul, one_smul, map_neg, map_prod]
    exact order_filtration_neg w Fr (hprod s)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
