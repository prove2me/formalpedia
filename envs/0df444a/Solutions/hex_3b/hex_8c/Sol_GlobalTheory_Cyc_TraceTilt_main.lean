-- Prove2me | solution 1 for GlobalTheory.Cyc.TraceTilt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:26:31.488922+00:00
-- url     : https://prove2.me/submissions/563ccccd-3584-4fa2-bb20-6114c3660fe1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_1f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjectiveStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumTranslateEq
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsLast
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Theorems.hex_1e.hex_3f.Thm_GlobalTheory_Cyc_TraceTilt_sum_shift
import Theorems.hex_84.hex_aa.Thm_GlobalTheory_Cyc_TraceTilt_exists_near_one
import Theorems.hex_67.hex_1b.Thm_GlobalTheory_Cyc_TraceTilt_approx_root
import Theorems.hex_8b.hex_73.Thm_GlobalTheory_Cyc_TraceTilt_mem_OC
import Theorems.hex_9d.hex_92.Thm_GlobalTheory_Cyc_TraceTilt_exists_tilt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_87.hex_44.Thm_GlobalTheory_T_cyclotomicTower_trace_almost_surjective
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TraceTilt
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (L : IntermediateField ℚ_[l] (Om l)) (S : Finset (GQ l)), Kinf K ≤ L → (∀ h ∈ Hinf K, ∀ x ∈ L, h x ∈ L) → (∀ s ∈ S, s ∈ Hinf K) → (∀ h ∈ Hinf K, ∃! s, s ∈ S ∧ s⁻¹ * h ∈ L.fixingSubgroup) → ∃ b : WCb l, (∀ n ∈ L.fixingSubgroup, AI.actWCb n b = b) ∧ ∑ s ∈ S, AI.actWCb s b = 1 := by
  intro l _ P AI K L S hKL hst hS hS'
  have hp : l.Prime := Fact.out
  have hl : (1 : ℝ) < l := by exact_mod_cast hp.one_lt
  have hNH : L.fixingSubgroup ≤ Hinf K := fun g hg x => hg ⟨x.1, hKL x.2⟩
  have hn : ∀ (g : GQ l) (x : Om l), ‖g x‖ = ‖x‖ := fun g x => by
    rw [← PadicComplex.norm_extends l, ← AI.actC_ext, AI.actC_norm, PadicComplex.norm_extends]
  obtain ⟨r, hr0, hr1, hroot⟩ := approx_root hn K L S hKL hst hS hS'
  obtain ⟨a, ha, hra, ha1⟩ := exists_near_one K (max r (l : ℝ)⁻¹) (le_max_of_le_left hr0)
    (max_lt hr1 (inv_lt_one_of_one_lt₀ hl))
  obtain ⟨b0, hb0L, hb01, hb0⟩ := GlobalTheory.T.cyclotomicTower_trace_almost_surjective l K L S hKL hst hS hS' a ha ha1
  let X := {c : Om l // ‖c‖ ≤ 1 ∧ ∀ n ∈ L.fixingSubgroup, n c = c}
  have hstep : ∀ b : X, ∃ c : X, ‖c.1 ^ l - b.1‖ ≤ r := fun b => by
    obtain ⟨c, hc, hc'⟩ := hroot b.1 b.2.1 b.2.2
    exact ⟨⟨c, hc⟩, hc'⟩
  choose f hf using hstep
  let b : ℕ → X := fun j => f^[j]
    ⟨b0, hb01, fun n hnL => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hnL b0 hb0L⟩
  obtain ⟨x, hxN, hx⟩ := exists_tilt AI L.fixingSubgroup S r hr0 hr1
    (fun j => ⟨((b j).1 : PadicComplex l), (mem_OC _).2 (by
      rw [PadicComplex.norm_extends]; exact (b j).2.1)⟩)
    (fun j n hnL => by
      change AI.actC n ((b j).1 : PadicComplex l) = ((b j).1 : PadicComplex l)
      rw [AI.actC_ext, (b j).2.2 n hnL])
    (fun j => by
      change ‖((b (j + 1)).1 : PadicComplex l) ^ l - ((b j).1 : PadicComplex l)‖ ≤ r
      have h1 := hf (b j)
      rw [← PadicComplex.norm_extends l, PadicComplex.coe_eq, map_sub, map_pow] at h1
      have h2 : b (j + 1) = f (b j) := Function.iterate_succ_apply' f j _
      rw [h2]
      exact h1)
    (by
      change _ < ‖∑ s ∈ S, AI.actC s (b0 : PadicComplex l)‖
      simp only [AI.actC_ext]
      have : ∑ s ∈ S, ((s b0 : Om l) : PadicComplex l) = (a : PadicComplex l) := by
        rw [← hb0]
        exact (map_sum (algebraMap (Om l) (PadicComplex l)) _ _).symm
      rw [this, PadicComplex.norm_extends]
      exact hra)
  have hte : ∀ (g : GQ l) (y : OCb l),
      AI.actWCb g (WittVector.teichmuller l (algebraMap (OCb l) (Cb l) y)) =
        WittVector.teichmuller l (algebraMap (OCb l) (Cb l) (AI.actT g y)) := fun g y => by
    rw [LocAinf.actWCb, WittVector.map_teichmuller, ← autCb_alg]
    rfl
  let F : GQ l → WCb l := fun g =>
    WittVector.teichmuller l (algebraMap (OCb l) (Cb l) (AI.actT g x))
  have hF : ∀ g h, AI.actWCb g (F h) = F (g * h) := fun g h => by
    simp only [F]
    rw [hte, map_mul AI.actT]
    rfl
  have hFv : ∀ g, ∀ v ∈ L.fixingSubgroup, F (g * v) = F g := fun g v hv => by
    simp only [F]
    rw [map_mul AI.actT, RingAut.mul_apply, hxN v hv]
  have ht : ∀ h ∈ Hinf K, AI.actWCb h (∑ s ∈ S, F s) = ∑ s ∈ S, F s := fun h hh => by
    rw [map_sum]
    simp only [hF]
    exact sum_shift (Hinf K) L.fixingSubgroup S hS hS' F (fun g v _ hv => hFv g v hv) h hh
  have hu : IsUnit (∑ s ∈ S, F s) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    rw [← WittVector.constantCoeff_apply, map_sum]
    simp only [F, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    rw [← map_sum]
    exact fun h => hx (IsFractionRing.injective (OCb l) (Cb l) (h.trans (map_zero _).symm))
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hwf : ∀ h ∈ Hinf K, AI.actWCb h w = w := fun h hh => by
    have h1 := congrArg (AI.actWCb h) hw
    rw [map_mul, map_one, ht h hh] at h1
    exact hu.mul_left_cancel (h1.trans hw.symm)
  refine ⟨F 1 * w, fun n hnL => ?_, ?_⟩
  · rw [map_mul, hF, hwf n (hNH hnL), mul_one n, ← hFv 1 n hnL, one_mul]
  · rw [← hw, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [map_mul, hF, hwf s (hS s hs), mul_one s]
end GlobalTheory.Cyc.TraceTilt
