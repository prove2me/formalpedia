-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.paired_lift_at_of_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:57:18.923352+00:00
-- url     : https://prove2.me/submissions/a5136b5c-6779-40c0-b9b4-79ac2565d291

import Definitions.hex_5d.hex_19.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Beyond44OfRestRawTail
import Definitions.hex_d0.hex_b9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TestFlat
import Definitions.hex_ad.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SegFormZeroRight
import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f1.hex_43.Thm_Formalism_MainNotions_ColumnSystems_Pf_famOK_zero
import Theorems.hex_9b.hex_be.Thm_Formalism_MainNotions_ColumnSystems_Pf_segForm_zero_left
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc : ℝ} (hW : WittIdent) (hT : TestFlatAt1)
    (hSrc : SrcHalfAt1 C0 CYb Cde Ck CD Cb CE1 CE2 13 Ct Cc) (hForm : FormAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) :
    PairLiftAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc := by
  classical
  intro X _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w hS hH hc hc1 e he
  haveI : Fact X.p.Prime := ⟨hS.1.prime⟩
  haveI := hS.1.frac_O
  obtain ⟨φ, hφ⟩ := hW X.p X.n' W Qq O Kf ι σ jO w hS.1
  letI : Algebra (WF X.p X.n') O := algOfIdent jO φ
  have hm : 1 ≤ X.m := Nat.one_le_iff_ne_zero.2 (NeZero.ne X.m)
  obtain ⟨h, h', Θ, Θ', Ξ, ⟨hΘ, hsrc, hgE⟩, ⟨he', hΘ', hsrc', hgE'⟩, hΞ, hPol, hpair⟩ :=
    hT X.p X.n' W Qq O Kf ι σ jO w hS.1 φ hφ X.m X.TT X.aT X.bT hm e he
  obtain ⟨κ, s, s', hκ, hmem, hform⟩ := hForm X W Qq O Kf ι σ jO w hS hH hc hc1

  have hF : ∀ (β : GlobalTheory X) (u : Vecs O C0 CE1 CE2 X), ∃ Fv : ↥(VHH (m := X.m) Kf X.TT X.aT X.bT),
      (¬ (KeptAll C0 CE1 CE2 X β ∧ FamOK O C0 CE1 CE2 Cm X β u) → Fv = 0) ∧
      (KeptAll C0 CE1 CE2 X β → FamOK O C0 CE1 CE2 Cm X β u →
        Fv ∈ CCe X.p ι σ w X.TT X.aT X.bT ⌊X.t0 C0 Ct⌋₊ X.c e ∧
        ∃ F, Fv = Θ F ∧ InWj w (liftSubst X.p X.n' O w 1 (hhLetters X.TT) (1 : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n'))
           (F : MvPolynomial ((X.TT × Bool) × Fin (X.m + 1)) (KK O)) -
            symFam (KK O) X.p C0 CE1 CE2 X β (s β u)) X.c) := by
    intro β u
    by_cases hk : KeptAll C0 CE1 CE2 X β ∧ FamOK O C0 CE1 CE2 Cm X β u
    · obtain ⟨F, hF1, hF2⟩ := hSrc X W Qq O Kf ι σ jO w hS hH hc hc1 φ hφ h Θ hΘ e he hsrc hgE β hk.1 (s β u)
        (hmem β u hk.1 hk.2).1
      exact ⟨Θ F, fun hn => absurd hk hn, fun _ _ => ⟨hF1, F, rfl, hF2⟩⟩
    · exact ⟨0, fun _ => rfl, fun a b => absurd ⟨a, b⟩ hk⟩
  have hG : ∀ (β : GlobalTheory X) (u : Vecs O C0 CE1 CE2 X), ∃ Gv : Module.Dual Kf ↥(VHH (m := X.m) Kf X.TT X.aT X.bT),
      (¬ (KeptAll C0 CE1 CE2 X β ∧ FamOK O C0 CE1 CE2 Cm X β u) → Gv = 0) ∧
      (KeptAll C0 CE1 CE2 X β → FamOK O C0 CE1 CE2 Cm X β u →
        Gv ∈ CCe' X.p ι σ w X.TT X.aT X.bT ⌊X.t0 C0 Ct⌋₊ X.c e ∧
        ∃ F, Gv = Ξ (Θ' F) ∧ InWj w (liftSubst X.p X.n' O w 1 (hhLetters X.TT) (1 : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n'))
           (F : MvPolynomial ((X.TT × Bool) × Fin (X.m + 1)) (KK O)) -
            symFam (KK O) X.p C0 CE1 CE2 X β (s' β u)) X.c) := by
    intro β u
    by_cases hk : KeptAll C0 CE1 CE2 X β ∧ FamOK O C0 CE1 CE2 Cm X β u
    · obtain ⟨F, hF1, hF2⟩ := hSrc X W Qq O Kf ι σ jO w hS hH hc hc1 φ hφ h' Θ' hΘ' e.dual he' hsrc' hgE' β
        hk.1 (s' β u) (hmem β u hk.1 hk.2).2
      exact ⟨Ξ (Θ' F), fun hn => absurd hk hn, fun _ _ => ⟨hΞ _ _ _ hF1, F, rfl, hF2⟩⟩
    · exact ⟨0, fun _ => rfl, fun a b => absurd ⟨a, b⟩ hk⟩
  choose Fv hFv0 hFv using hF
  choose Gv hGv0 hGv using hG
  refine ⟨κ, Fv, Gv, hκ, ?_, ?_⟩
  · intro β u hu
    by_cases hk : KeptAll C0 CE1 CE2 X β
    · exact ⟨(hFv β u hk hu).1, (hGv β u hk hu).1⟩
    · rw [hFv0 β u fun hh => hk hh.1, hGv0 β u fun hh => hk hh.1]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · intro β u β' u' hu hu' a ha
    have hinj : Function.Injective (algebraMap O (KK O)) := IsFractionRing.injective O (KK O)
    by_cases hk : KeptAll C0 CE1 CE2 X β
    · by_cases hk' : KeptAll C0 CE1 CE2 X β'
      · obtain ⟨-, F, hF1, hF2⟩ := hFv β u hk hu
        obtain ⟨-, F', hF1', hF2'⟩ := hGv β' u' hk' hu'
        obtain ⟨ν, hν⟩ := hform β u β' u' hk hk' hu hu' a ha _ (hPol F) _ (hPol F') hF2 hF2'
        exact ⟨ν, by rw [hF1, hF1']; exact hpair F F' _ hν⟩
      · refine ⟨0, ?_⟩
        rw [hGv0 β' u' fun hh => hk' hh.1]
        have hne : β ≠ β' := fun hh => hk' (hh ▸ hk)
        rw [if_neg hne]
        simp [beHH]
    · refine ⟨0, ?_⟩
      rw [hFv0 β u fun hh => hk hh.1]
      obtain ⟨j0, hj0⟩ := not_forall.1 hk
      have hu0 : u j0 = 0 := famOK_zero hu hj0
      have ha0 : a j0 = 0 := by
        have := ha j0
        rw [hu0, segForm_zero_left] at this
        exact hinj (by rw [← this, map_zero])
      have hprod : ∏ j, a j = 0 := Finset.prod_eq_zero (Finset.mem_univ j0) ha0
      rw [hprod]
      simp [beHH]
end Formalism.MainNotions.ColumnSystems.Pf
