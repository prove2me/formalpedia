-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.liftVecAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:48:16.216145+00:00
-- url     : https://prove2.me/submissions/065cf595-f4bf-493d-a4da-a4ec3a4b81ef

import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_e0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairLift
import Theorems.hex_cf.hex_dd.Thm_Formalism_MainNotions_ColumnSystems_Pf_vLEO_mul
import Theorems.hex_7f.hex_62.Thm_Formalism_MainNotions_ColumnSystems_Pf_vLEO_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc H : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (h : PairLiftAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc) : LiftVecAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc := by
  classical
  intro X _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w hS hH hc Dj g hD hBD hcD e he
  have hD1 : D1num X := ⟨hS.1.prime, hS.1.five_le, hS.1.two_le, hS.1.even⟩
  have hs := hstd X hD1 hH hc
  have hw : Irreducible w := hS.2.1
  have h2 : w ^ 2 = (X.p : O) := hS.1.w_sq
  have hkap : 0 ≤ X.kap0 := by
    have hk : 0 ≤ X.k := by unfold Loc.k; positivity
    have hN : 0 ≤ X.N := by unfold Loc.N; positivity
    have hp : (1 : ℝ) < (X.p : ℝ) := by have := hs.p5; exact_mod_cast (by omega : 1 < X.p)
    have hl : 0 ≤ Real.logb X.p X.a := by
      unfold Real.logb
      exact div_nonneg (le_trans zero_le_one hs.loga) (Real.log_nonneg hp.le)
    unfold Loc.kap0 kap0G4
    positivity
  have hc1 : 1 ≤ X.c := by
    have hsum : 0 ≤ ∑ j, Dj j := Finset.sum_nonneg fun j _ => hD j
    have : (0 : ℝ) < (X.c : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨κ, F, G, hκ, hmem, hpair⟩ := h X W Qq O Kf ι σ jO w hS hH hc hc1 e he
  choose x y β z hxy hsupp hz hform using hBD
  have hfx : ∀ I : (∀ j, Fin (g j)), FamOK O C0 CE1 CE2 Cm X (fun j => β j (I j)) (fun j => x j (I j)) :=
    fun I j => ⟨(hxy j (I j)).1, fun b hb => (hsupp j (I j) b hb).1⟩
  have hfy : ∀ I : (∀ j, Fin (g j)), FamOK O C0 CE1 CE2 Cm X (fun j => β j (I j)) (fun j => y j (I j)) :=
    fun I j => ⟨(hxy j (I j)).2, fun b hb => (hsupp j (I j) b hb).2⟩
  refine ⟨fun I => F (fun j => β j (I j)) (fun j => x j (I j)), fun I => G (fun j => β j (I j)) (fun j => y j (I j)),
    fun I => κ (fun j => β j (I j)) * ∏ j, z j (I j), fun I => (hmem _ _ (hfx I)).1, fun I => (hmem _ _ (hfy I)).2, ?_, ?_⟩
  · intro I
    have hp := vLEO_prod hw h2 Finset.univ (fun j => z j (I j)) Dj fun j _ => hz j (I j)
    refine ⟨mul_ne_zero (hκ _).1 hp.1, ?_⟩
    have := vLEO_mul hw h2 (hκ _).1 hp.1 (hκ (fun j => β j (I j))).2 hp.2
    rwa [add_comm] at this
  · intro I J
    obtain ⟨ν, hν⟩ := hpair _ _ _ _ (hfx I) (hfy J) (fun j => if I j = J j then z j (I j) else 0) (fun j => by
      rw [hform j (I j) (J j)]
      split_ifs <;> simp)
    refine ⟨ν, ?_⟩
    rw [hν]
    congr 2
    by_cases hIJ : I = J
    · subst hIJ
      simp
    · rw [if_neg hIJ]
      obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hIJ
      have h0 : (∏ j, if I j = J j then z j (I j) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0)
      rw [h0, mul_zero]
      simp
end Formalism.MainNotions.ColumnSystems.Pf
