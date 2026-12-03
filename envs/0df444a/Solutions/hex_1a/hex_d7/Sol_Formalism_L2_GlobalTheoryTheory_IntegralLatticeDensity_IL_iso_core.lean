-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.iso_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:41.480199+00:00
-- url     : https://prove2.me/submissions/255e8230-b5e8-4017-935d-6a171db36741

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_avg_sub
import Theorems.hex_fd.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_crD_U
import Theorems.hex_7b.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_crD_smul
import Theorems.hex_a7.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_al_mul_conj
import Theorems.hex_7f.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_crD_shift
import Theorems.hex_8d.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_ep_mul_conj
import Theorems.hex_98.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_ep_eq_one_iff
import Theorems.hex_f9.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_int_shift
import Theorems.hex_4f.hex_0e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_int_zero_of_char
import Theorems.hex_10.hex_4f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_intOn_of_full
import Theorems.hex_72.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_countable_of_full
import Theorems.hex_b0.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_fd_of_full
import Theorems.hex_a9.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_full_inf
import Theorems.hex_8b.hex_7f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_dens_cont
import Theorems.hex_dc.hex_76.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_crD_cont
import Theorems.hex_a0.hex_d8.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_crD_self
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_normSq_eq
import Theorems.hex_9a.hex_07.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_crD_Mper
import Theorems.hex_4c.hex_55.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_trm_cont
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1b.hex_0e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Iop_mem_ThSp
import Theorems.hex_c1.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_dens_periodic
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
import Theorems.hex_83.hex_a6.Thm_UpperTheory_Reformulated_B_Qj15_ep_eq_one_iff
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
theorem _root_.solution (T : Tor D) {La₁ La₂ : AddSubgroup (VC D N N')}
    (h₁ : FullLat La₁) (h₂ : FullLat La₂)
    [Finite (La₂ ⧸ La₁.addSubgroupOf La₂)] [Finite (La₁ ⧸ La₂.addSubgroupOf La₁)]
    (hZ : ∀ x ∈ La₂, ∀ y ∈ La₂, ∃ b : ℤ, (Hf D T x y).im = b)
    (hS : SemiChar T La₂)
    (hSD : ∀ v ∈ La₂, (∀ y ∈ La₁, ∃ b : ℤ, (Hf D T v y).im = b) → v ∈ La₁)
    {G : VC D N N' → ℂ} (hG : G ∈ ThSp D T La₁) :
    normSq D T La₂ (Iop D T La₁ La₂ G) = normSq D T La₁ G := by
  classical
  set M := La₁ ⊓ La₂ with hMdef
  have hM : FullLat M := full_inf h₁ h₂
  haveI : Countable La₁ := countable_of_full h₁
  haveI : Countable La₂ := countable_of_full h₂
  haveI : Countable M := countable_of_full hM
  haveI : Finite (La₁ ⧸ M.addSubgroupOf La₁) := by
    rw [hMdef, AddSubgroup.inf_addSubgroupOf_left]; infer_instance
  haveI : Finite (La₂ ⧸ M.addSubgroupOf La₂) := by
    rw [hMdef, AddSubgroup.inf_addSubgroupOf_right]; infer_instance
  obtain ⟨t, ht⟩ := fd_of_full hM
  have hs₁ := Classical.epsilon_spec (fd_of_full h₁)
  have hs₂ := Classical.epsilon_spec (fd_of_full h₂)
  have hGc : Continuous G := hG.1.continuous

  have hA : normSq D T La₁ G = ⨍ z in t, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens D T G z := by
    rw [normSq_eq]
    exact (avg_sub inf_le_left hs₁ ht _ (fun z => by unfold Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens; positivity)
      (dens_cont T hGc) fun g hg z => Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens_periodic T La₁ G hG g hg z).symm

  have hIG := Iop_mem_ThSp T hS hG
  have hB : normSq D T La₂ (Iop D T La₁ La₂ G) =
      ⨍ z in t, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens D T (Iop D T La₁ La₂ G) z := by
    rw [normSq_eq]
    exact (avg_sub inf_le_right hs₂ ht _ (fun z => by unfold Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens; positivity)
      (dens_cont T hIG.1.continuous)
      fun g hg z => Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens_periodic T La₂ _ hIG g hg z).symm
  rw [hA, hB]
  haveI := Fintype.ofFinite (La₂ ⧸ La₁.addSubgroupOf La₂)
  set Q := La₂ ⧸ La₁.addSubgroupOf La₂
  set k := Fintype.card Q
  have hk : k ≠ 0 := Fintype.card_ne_zero
  have hidx : (La₁.addSubgroupOf La₂).index = k := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  let xr : Q → VC D N N' := fun q => ((Quotient.out q : La₂) : VC D N N')
  have hxr : ∀ q, xr q ∈ La₂ := fun q => (Quotient.out q).2
  set c : ℂ := Complex.ofReal ((Real.sqrt (k : ℝ))⁻¹)
  have hI : ∀ z, Iop D T La₁ La₂ G z = c * ∑ q : Q, trm T G (xr q) z := by
    intro z
    simp only [Iop, hidx, finsum_eq_sum_of_fintype, trm, c, xr]
    push_cast; rfl

  have hdens : ∀ z, ((Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens D T (Iop D T La₁ La₂ G) z : ℝ) : ℂ) =
      c * starRingEnd ℂ c * ∑ q : Q, ∑ q' : Q, crD T (trm T G (xr q)) (trm T G (xr q')) z := by
    intro z
    rw [← crD_self]
    have e1 : crD T (Iop D T La₁ La₂ G) (Iop D T La₁ La₂ G) z =
        c * starRingEnd ℂ c * ((∑ q : Q, trm T G (xr q) z) *
          starRingEnd ℂ (∑ q' : Q, trm T G (xr q') z) *
          (Real.exp (-Real.pi * (Hf D T z z).re) : ℂ)) := by
      simp only [crD, hI, map_mul]; ring
    rw [e1, map_sum, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    rfl
  have hint : ∀ q q' : Q, IntegrableOn (crD T (trm T G (xr q)) (trm T G (xr q'))) t volume :=
    fun q q' => intOn_of_full hM ht _ (crD_cont T (trm_cont T hGc _) (trm_cont T hGc _))
      (crD_Mper T hG hZ (hxr q) (hxr q'))

  have hoff : ∀ q q' : Q, q ≠ q' → ∫ z in t, crD T (trm T G (xr q)) (trm T G (xr q')) z = 0 := by
    intro q q' hqq
    have hnot : xr q - xr q' ∉ La₁ := by
      intro hin
      apply hqq
      rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', QuotientAddGroup.eq,
        AddSubgroup.mem_addSubgroupOf]
      have : ((-Quotient.out q + Quotient.out q' : La₂) : VC D N N') = -(xr q - xr q') := by
        simp only [xr, AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel
      rw [this]; exact La₁.neg_mem hin
    have hex : ∃ y ∈ La₁, ∀ b : ℤ, (Hf D T (xr q - xr q') y).im ≠ b := by
      by_contra hcon
      push Not at hcon
      exact hnot (hSD _ (La₂.sub_mem (hxr q) (hxr q')) hcon)
    obtain ⟨y, hy, hb⟩ := hex
    refine int_zero_of_char ht _ (crD_Mper T hG hZ (hxr q) (hxr q')) y _ ?_
      (fun z => by rw [crD_shift T hG hy, ep_mul_conj])
    intro h1
    obtain ⟨n, hn⟩ := (ep_eq_one_iff _).1 h1
    exact hb n hn

  have hdiag : ∀ q : Q, ∫ z in t, crD T (trm T G (xr q)) (trm T G (xr q)) z =
      ∫ z in t, ((Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens D T G z : ℝ) : ℂ) := by
    intro q
    have h1 : ∀ z, crD T (trm T G (xr q)) (trm T G (xr q)) z =
        ((Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens D T G (z + xr q) : ℝ) : ℂ) := by
      intro z
      have := crD_smul T (al D T (xr q)) (al D T (xr q)) (U D T (xr q) G) (U D T (xr q) G) z
      show crD T (fun w => al D T (xr q) * U D T (xr q) G w)
        (fun w => al D T (xr q) * U D T (xr q) G w) z = _
      rw [this, al_mul_conj, one_mul, crD_U, crD_self]
    simp only [h1]
    exact int_shift ht (fun z => ((Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens D T G z : ℝ) : ℂ))
      (fun m hm z => by rw [Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens_periodic T La₁ G hG m hm.1 z]) (xr q)
  have hsum : ∫ z in t, ((Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens D T (Iop D T La₁ La₂ G) z : ℝ) : ℂ) =
      c * starRingEnd ℂ c * (k * ∫ z in t, ((Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens D T G z : ℝ) : ℂ)) := by
    simp only [hdens]
    rw [integral_const_mul, integral_finsetSum _ fun q _ => ?_]
    · congr 1
      rw [Finset.sum_congr rfl fun q _ => integral_finsetSum _ fun q' _ => hint q q']
      rw [Finset.sum_congr rfl fun q _ => Finset.sum_eq_single q (fun q' _ h => hoff q q' (Ne.symm h))
        (fun h => absurd (Finset.mem_univ q) h)]
      simp only [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    · exact integrable_finsetSum _ fun q' _ => hint q q'
  have hcc : c * starRingEnd ℂ c * (k : ℂ) = 1 := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hr : (Real.sqrt (k : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ * (k : ℝ) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀ hk']
    simp only [c, Complex.conj_ofReal]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hr, Complex.ofReal_one]
  have hreal : ∫ z in t, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens D T (Iop D T La₁ La₂ G) z =
      ∫ z in t, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.dens D T G z := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, hsum, ← mul_assoc, hcc, one_mul]
  rw [setAverage_eq, setAverage_eq, hreal]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
