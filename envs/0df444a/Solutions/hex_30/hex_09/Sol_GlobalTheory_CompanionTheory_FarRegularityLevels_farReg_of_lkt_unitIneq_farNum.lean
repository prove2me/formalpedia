-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FarRegularityLevels.farReg_of_lkt_unitIneq_farNum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:05:17.958257+00:00
-- url     : https://prove2.me/submissions/337aac9e-2220-41c0-9b6c-08355e583371

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_b1.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FarRegOfLktUnitIneqFarNum
import Theorems.hex_af.hex_ad.Thm_GlobalTheory_CompanionTheory_FarRegularityLevels_rho_sum
import Theorems.hex_df.hex_eb.Thm_GlobalTheory_CompanionTheory_FarRegularityLevels_abs_rhoC_le
import Theorems.hex_9e.hex_f1.Thm_GlobalTheory_CompanionTheory_FarRegularityLevels_two_rhoC_int
import Theorems.hex_cf.hex_78.Thm_GlobalTheory_CompanionTheory_FarRegularityLevels_rhoC_lt
import Theorems.hex_6e.hex_0e.Thm_GlobalTheory_CompanionTheory_FarRegularityLevels_exists_lev
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_57.hex_70.Thm_Formalism_REAL_rhoStd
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FarRegularityLevels
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open PI.UpqRep (rhoC rhoN lowK nsq vNormSq)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.FarRegularityLevels
theorem _root_.solution : LKTExists → Renumber → UnitIneq → COBlock → FarNum → FarReg := by
  intro hLK hRn hUI hCO hFN n C δ hδ
  obtain ⟨K2, hK2⟩ := hUI n
  obtain ⟨K1, hK1⟩ := hCO n
  obtain ⟨N₀, hN⟩ := hFN n C δ (max K1 K2) hδ
  refine ⟨N₀, ?_⟩
  intro ε V _ _ E hE χ N hV hUn hLF hInt hSC hN₀ hsep hbd
  obtain ⟨γ, u, hu, hKH, hMin, hγint, hdom⟩ := hLK n ε V E hE hV hUn hLF hInt

  obtain ⟨s, hs⟩ : ∃ s : Equiv.Perm (Fin n), Antitone (xv ε γ ∘ s) := by
    refine ⟨Tuple.sort (fun a => - xv ε γ a), fun a b hab => ?_⟩
    have := Tuple.monotone_sort (fun a => - xv ε γ a) hab
    simp only [Function.comp_apply] at this ⊢
    linarith
  have hblk : ∀ a b, a < b → ε a = ε b → xv ε γ b < xv ε γ a := by
    intro a b hab he
    have h1 := hdom a b hab he
    have h2 := rhoC_lt ε hab he
    simp only [xv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hord : ∀ a b, a < b → ε (s a) = ε (s b) → s a < s b := by
    intro a b hab he
    by_contra hc
    have hne : s a ≠ s b := fun h => hab.ne (s.injective h)
    have hlt : s b < s a := lt_of_le_of_ne (not_lt.1 hc) hne.symm
    have h1 := hblk (s b) (s a) hlt he.symm
    have h2 := hs hab.le
    simp only [Function.comp_apply] at h2
    linarith
  obtain ⟨hE', hUn', hLF', hSC', hKH', hMin', hrho⟩ := hRn n ε V E hE s hord
  have hUn2 := hUn' hUn
  have hLF2 := hLF' hLF
  have hSC2 := hSC' χ hSC
  have hKH2 := (hKH' γ u).1 hKH
  have hMin2 := (hMin' γ).1 hMin
  have hx' : xv (ε ∘ s) (γ ∘ s) = xv ε γ ∘ s := by
    funext a
    simp only [xv, hrho, Pi.add_apply, Pi.smul_apply, Function.comp_apply]
  have hanti : Antitone (xv (ε ∘ s) (γ ∘ s)) := by rw [hx']; exact hs
  have hLc : (0 : ℝ) ≤ Lc n := by unfold Lc; positivity
  obtain ⟨lev, hmono, hgap, hspread⟩ := exists_lev _ hanti hLc
  have hG : Gapped (ε ∘ s) (γ ∘ s) lev (Lc n) := ⟨hanti, hmono, hgap⟩
  have hKU : CompanionTheory.D.DSIC.KUnit (ε ∘ s) (fun a b => E (s a) (s b)) := by
    intro a b he x y
    have h1 := hUn2 a b x y
    have h2 : Formalism.REAL.sgn (ε ∘ s) a b = 1 := if_pos he
    rw [h2] at h1
    simpa using h1
  obtain ⟨σ, hσ⟩ := hK1 (ε ∘ s) (γ ∘ s) lev V (fun a b => E (s a) (s b)) hE' χ hG hKU hLF2 hMin2 hSC2 ⟨u, hu, hKH2⟩
  have hcas := hK2 (ε ∘ s) V (fun a b => E (s a) (s b)) hE' χ (γ ∘ s) u hUn2 hSC2 hu hKH2
  have hinj : Function.Injective lev := by
    refine hN χ (xv (ε ∘ s) (γ ∘ s)) (rhoC (ε ∘ s)) lev σ N hanti hmono (abs_rhoC_le _) hspread ?_ ?_ hsep hbd hN₀
    · exact fun c => (hσ c).trans (le_max_left _ _)
    · have e : nsq (γ ∘ s + rhoC (ε ∘ s)) = ∑ a, (xv (ε ∘ s) (γ ∘ s) a - rhoC (ε ∘ s) a) ^ 2 := by
        unfold PI.UpqRep.nsq PI.UpqRep.dot
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [xv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [← e]
      exact hcas.trans (by linarith [le_max_right K1 K2])

  have hstep : ∀ a b : Fin n, a < b → Lc n ≤ xv (ε ∘ s) (γ ∘ s) a - xv (ε ∘ s) (γ ∘ s) b := by
    intro a b hab
    exact hgap a b (lt_of_le_of_ne (hmono hab.le) fun h => hab.ne (hinj h))
  have hLbig : (n : ℝ) + 1 ≤ Lc n := by
    unfold Lc
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
  have hlow : lowK (ε ∘ s) (xv (ε ∘ s) (γ ∘ s) - Formalism.QuantumDeterminants.rhoStd n) = γ ∘ s := by
    funext a
    have h1 := rho_sum (ε ∘ s) a
    simp only [lowK, xv, Formalism.QuantumDeterminants.rhoStd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  refine ⟨s, xv (ε ∘ s) (γ ∘ s) - Formalism.QuantumDeterminants.rhoStd n, ⟨?_, ?_⟩, hord, ?_, u, hu, ?_⟩
  · intro a b hab
    have h1 := hstep a b hab
    have h2 : ((b : ℕ) : ℝ) < n := by exact_mod_cast b.isLt
    have h3 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [Formalism.QuantumDeterminants.rhoStd, Pi.sub_apply]
    linarith
  · intro a
    obtain ⟨m, hm⟩ := hγint (s a)
    obtain ⟨k, hk⟩ := two_rhoC_int (ε ∘ s) a
    refine ⟨m + k - (n : ℤ) + 1 + (a : ℕ), ?_⟩
    simp only [xv, Formalism.QuantumDeterminants.rhoStd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    push_cast
    rw [hm, hk]
    ring
  · intro μ x hx hμ
    show vNormSq (ε ∘ s) (lowK (ε ∘ s) _) ≤ _
    rw [hlow]
    exact hMin2 μ x hx hμ
  · show KHighest (ε ∘ s) (fun a b => E (s a) (s b)) (lowK (ε ∘ s) _) u
    rw [hlow]
    exact hKH2
end GlobalTheory.CompanionTheory.FarRegularityLevels
