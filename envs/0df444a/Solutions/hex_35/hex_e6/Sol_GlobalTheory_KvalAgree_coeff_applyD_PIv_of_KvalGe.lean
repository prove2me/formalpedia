-- Prove2me | solution 1 for GlobalTheory.KvalAgree.coeff_applyD_PIv_of_KvalGe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:15.405517+00:00
-- url     : https://prove2.me/submissions/96f3b0c7-9950-4802-bf2b-a527a0689b88

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_05.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffApplyDPIvOfKvalGe
import Theorems.hex_86.hex_20.Thm_GlobalTheory_KvalAgree_mem_of_norm_le
import Theorems.hex_7d.hex_84.Thm_GlobalTheory_KvalAgree_applyD_zero
import Theorems.hex_3d.hex_8e.Thm_GlobalTheory_KvalAgree_applyD_neg
import Theorems.hex_45.hex_ec.Thm_GlobalTheory_KvalAgree_map_applyD_psi
import Theorems.hex_9b.hex_1b.Thm_GlobalTheory_KvalAgree_colHt_eq
import Theorems.hex_cd.hex_fe.Thm_GlobalTheory_KvalAgree_toFin_injective
import Theorems.hex_0c.hex_f8.Thm_GlobalTheory_KvalAgree_zi_injective
import Theorems.hex_b6.hex_ab.Thm_GlobalTheory_KvalAgree_fi_injective
import Theorems.hex_71.hex_51.Thm_GlobalTheory_KvalAgree_colDet_alt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.KvalAgree
open Formalism.L2.G.Pend (k0ToC)
namespace GlobalTheory.KvalAgree
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (X : Sys p) (j : ℕ) (v : X.Pl) [NeZero (X.G.P.n' v)] (nu : ZMod (X.G.P.n' v) → YoungDiagram), (∀ s r, (((nu s).rowLen r : ℕ) : ℤ) = X.nuv v (j + 1) (toFin s) (r + 1)) → ∀ (f : MvPowerSeries (X.ZA j) (FormalGroupSystem.K0 p)) (g : ℝ), product_zeroth_first_parts.KvalGe (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) p nu (MvPowerSeries.map (Formalism.L2.G.Pend.k0ToC p) (inLetters (resV (fun z : Zidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) => (⟨v, z⟩ : X.ZA j)) f))) g → ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ), ∃ a : FormalGroupSystem.WW p, MvPolynomial.coeff n (applyD (X.PIv j I v) f) = (p : FormalGroupSystem.K0 p) ^ ⌈g⌉ * algebraMap (FormalGroupSystem.WW p) (FormalGroupSystem.K0 p) a := by
  intro p _ X j v _ nu hnu f g hK I n
  have hTh : ∀ m, MvPowerSeries.coeff m (MvPowerSeries.map (Formalism.L2.G.Pend.k0ToC p) (inLetters (resV (fun z : Zidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) => (⟨v, z⟩ : X.ZA j)) f))) =
      k0ToC p (MvPowerSeries.coeff (Finsupp.mapDomain (zi X j v) m) f) := by
    intro m
    rw [MvPowerSeries.coeff_map]
    congr 1
    show MvPowerSeries.coeff (Finsupp.mapDomain _ (Finsupp.mapDomain _ m)) f = _
    rw [← Finsupp.mapDomain_comp]
    rfl
  have hrow : ∀ s : ZMod (X.G.P.n' v), (X.nuv v (j + 1) (toFin s) 1).toNat = (nu s).rowLen 0 := by
    intro s
    rw [show (1 : ℕ) = 0 + 1 from rfl, ← hnu s 0, Int.toNat_natCast]
  have hbij : Function.Bijective (toFin : ZMod (X.G.P.n' v) → Fin (X.G.P.n' v)) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨toFin_injective, by simp [ZMod.card]⟩
  have hP : X.PIv j I v = ∏ s : ZMod (X.G.P.n' v), ∏ c : Fin ((nu s).rowLen 0),
      colDet X j v (toFin s) ((nu s).colLen c) (I v (toFin s) c) := by
    unfold Sys.PIv
    symm
    refine Fintype.prod_bijective toFin hbij _ _ fun s => ?_
    rw [hrow s, Finset.prod_range]
    refine Finset.prod_congr rfl fun c _ => ?_
    show _ = colDet X j v (toFin s) (X.colHt v (j + 1) (toFin s) c) (I v (toFin s) c)
    rw [colHt_eq X j v (nu s) (toFin s) (hnu s)]
  by_cases hz : ∃ (s : ZMod (X.G.P.n' v)) (c : Fin ((nu s).rowLen 0)),
      colDet X j v (toFin s) ((nu s).colLen c) (I v (toFin s) c) = 0
  · obtain ⟨s, c, h0⟩ := hz
    have h1 : X.PIv j I v = 0 := by
      rw [hP]
      exact Finset.prod_eq_zero (Finset.mem_univ s) (Finset.prod_eq_zero (Finset.mem_univ c) h0)
    rw [h1, applyD_zero]
    exact ⟨0, by simp⟩
  · push_neg at hz
    have hch := fun (s : ZMod (X.G.P.n' v)) (c : Fin ((nu s).rowLen 0)) =>
      (colDet_alt X j v s ((nu s).colLen c) (I v (toFin s) c)).resolve_left (hz s c)
    choose e u he using hch
    have hG : X.PIv j I v = (((∏ s, ∏ c, u s c : ℤˣ) : ℤ) : MvPolynomial (X.ZA j) (MvPolynomial (X.FrI j) ℤ)) *
        psi (zi X j v) (fi X j v) (product_zeroth_first_parts.Gxz (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) nu (fun s c => e s c)) := by
      rw [hP]
      unfold product_zeroth_first_parts.Gxz
      simp only [he, map_prod, Finset.prod_mul_distrib, Units.coe_prod, Int.cast_prod]
    have hkey : ∃ a : FormalGroupSystem.WW p, MvPolynomial.coeff n (applyD (psi (zi X j v) (fi X j v)
        (product_zeroth_first_parts.Gxz (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) nu (fun s c => e s c))) f) =
        (p : FormalGroupSystem.K0 p) ^ ⌈g⌉ * algebraMap (FormalGroupSystem.WW p) (FormalGroupSystem.K0 p) a := by
      apply mem_of_norm_le
      rw [← MvPolynomial.coeff_map, map_applyD_psi (zi X j v) (fi X j v) (zi_injective X j v) f _ hTh]
      by_cases hn : ∃ m, Finsupp.mapDomain (fi X j v) m = n
      · obtain ⟨m, rfl⟩ := hn
        rw [MvPolynomial.coeff_rename_mapDomain _ (fi_injective X j v)]
        exact hK (fun s c => e s c) m
      · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun w hw => absurd ⟨w, hw⟩ hn), norm_zero]
        positivity
    obtain ⟨a, ha⟩ := hkey
    rcases Int.units_eq_one_or (∏ s, ∏ c, u s c) with h1 | h1
    · refine ⟨a, ?_⟩
      rw [hG, h1]
      simpa using ha
    · refine ⟨-a, ?_⟩
      rw [hG, h1]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, applyD_neg,
        MvPolynomial.coeff_neg, ha, map_neg, mul_neg]
end GlobalTheory.KvalAgree
