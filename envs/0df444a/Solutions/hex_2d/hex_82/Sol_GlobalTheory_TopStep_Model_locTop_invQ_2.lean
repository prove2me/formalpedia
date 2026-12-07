-- Prove2me | solution 2 for GlobalTheory.TopStep.Model.locTop_invQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:51.238097+00:00
-- url     : https://prove2.me/submissions/59405914-4845-48ec-92b8-0d9c5f91ba50

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Theorems.hex_02.hex_e9.Thm_GlobalTheory_TopStep_Model_entB_topQ
import Theorems.hex_08.hex_ed.Thm_GlobalTheory_TopStep_Model_suppQ_of_ne
import Theorems.hex_09.hex_15.Thm_GlobalTheory_TopStep_Model_move_small
import Theorems.hex_da.hex_c0.Thm_GlobalTheory_TopStep_Model_suppQ_move
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_TopStep_atNL_last
import Theorems.hex_16.hex_70.Thm_GlobalTheory_TopStep_intAt_nat
import Theorems.hex_63.hex_90.Thm_GlobalTheory_TopStep_intAt_neg
import Theorems.hex_a8.hex_d6.Thm_GlobalTheory_TopStep_intAt_pow
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
import Theorems.hex_bc.hex_ee.Thm_GlobalTheory_TopStep_unitV_det_congr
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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


section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep.Model
section Q
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
private theorem phiQ_congr_of_entB_congr {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
    (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k₀ r c' n' c n : ℕ) {x x' : HomE E (n' + c') (n + c)}
    (h : ∀ p p', ∃ w, IntAt P w ∧
      LocE.entB (qOf P) k₀ c' n' c n 0 0 x' p p' = LocE.entB (qOf P) k₀ c' n' c n 0 0 x p p' + (qOf P : E) * w)
    (hZ : ∀ p p', ¬ (p < n + c ∧ p' < n' + c') → IntAt P (LocE.entB (qOf P) k₀ c' n' c n 0 0 x p p')) :
    LocE.PhiQ (qOf P) ξ k₀ r c' n' c n x' = LocE.PhiQ (qOf P) ξ k₀ r c' n' c n x := by
  choose w hw e using h
  have hqI : IntAt P (qOf P : E) := intAt_nat _
  have hq : ((qOf P : ℕ) : E) ≠ 0 := qOf_ne_zero
  have ediv : ∀ p p', LocE.entB (qOf P) k₀ c' n' c n 0 0 x' p p' / (qOf P : E) =
      LocE.entB (qOf P) k₀ c' n' c n 0 0 x p p' / (qOf P : E) + w p p' := by
    intro p p'; rw [e]; field_simp
  have c1 : (∀ p p', p < n + c → p' < n' + c' → IntAt P (LocE.entB (qOf P) k₀ c' n' c n 0 0 x' p p')) ↔
      (∀ p p', p < n + c → p' < n' + c' → IntAt P (LocE.entB (qOf P) k₀ c' n' c n 0 0 x p p')) := by
    constructor
    · intro H p p' h1 h2
      have h3 := (H p p' h1 h2).add (intAt_neg (hqI.mul (hw p p')))
      rwa [e, add_neg_cancel_right] at h3
    · intro H p p' h1 h2
      rw [e]; exact (H p p' h1 h2).add (hqI.mul (hw p p'))
  have c2 : (∀ p p', r ≤ p → p < n + c → p' < r → IntAt P (LocE.entB (qOf P) k₀ c' n' c n 0 0 x' p p' / (qOf P : E))) ↔
      (∀ p p', r ≤ p → p < n + c → p' < r → IntAt P (LocE.entB (qOf P) k₀ c' n' c n 0 0 x p p' / (qOf P : E))) := by
    constructor
    · intro H p p' h1 h2 h3
      have h4 := (H p p' h1 h2 h3).add (intAt_neg (hw p p'))
      rwa [ediv, add_neg_cancel_right] at h4
    · intro H p p' h1 h2 h3
      rw [ediv]; exact (H p p' h1 h2 h3).add (hw p p')
  unfold LocE.PhiQ
  by_cases H : (∀ p p', p < n + c → p' < n' + c' → IntAt P (LocE.entB (qOf P) k₀ c' n' c n 0 0 x p p')) ∧
      (∀ p p', r ≤ p → p < n + c → p' < r → IntAt P (LocE.entB (qOf P) k₀ c' n' c n 0 0 x p p' / (qOf P : E)))
  · have H' := And.intro (c1.2 H.1) (c2.2 H.2)
    rw [if_pos H, if_pos H']
    apply unitV_det_congr
    intro i j
    have hi : IntAt P (LocE.entB (qOf P) k₀ c' n' c n 0 0 x i.1 j.1) := by
      by_cases hr : i.1 < n + c ∧ j.1 < n' + c'
      · exact H.1 _ _ hr.1 hr.2
      · exact hZ _ _ hr
    refine ⟨?_, hi, ?_⟩
    · rw [e]; exact hi.add (hqI.mul (hw _ _))
    · rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hq]; exact hw _ _
  · have H' : ¬ ((∀ p p', p < n + c → p' < n' + c' → IntAt P (LocE.entB (qOf P) k₀ c' n' c n 0 0 x' p p')) ∧
      (∀ p p', r ≤ p → p < n + c → p' < r → IntAt P (LocE.entB (qOf P) k₀ c' n' c n 0 0 x' p p' / (qOf P : E)))) :=
      fun H2 => H ⟨c1.1 H2.1, c2.1 H2.2⟩
    rw [if_neg H, if_neg H']
end Q
section Depth
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
end Depth
section Kernel
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ} {u : Pr.Word}
end Kernel
end GlobalTheory.TopStep.Model
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep GlobalTheory.TopStep.Model
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
namespace GlobalTheory.TopStep.Model
theorem _root_.solution (hm : R.m = m2 + 2) (hc : cst.Ok) {P : rowSG Pr sel mu} (hP : P.1 ∉ Pr.vGs) (hD : 2 * cst.M ≤ cst.D P)
    (c : TopDepth R cst.M) {κ : GLint X.E (R.N R.m) P.1} (hκ : κ ∈ prinCong _ P.1 c.1)
    (y : HomE X.E (R.N (m2 + 1)) (R.N R.m)) {y' : Sp X.E (R.N (m2 + 1))} (hy' : ∀ i, IntAt P.1 ((qOf P.1 : X.E) ^ cst.M * y' i)) :
    locTop Ch sel mu cst m2 P (κ.1.toLinearMap ∘ₗ y) y' = locTop Ch sel mu cst m2 P y y' := by
  have hq : ((qOf P.1 : ℕ) : X.E) ≠ 0 := qOf_ne_zero
  have hqI : IntAt P.1 (qOf P.1 : X.E) := intAt_nat _
  have hc2 := c.2
  have hmax : 2 * R.m + 2 * cst.M ≤ c.1 := le_trans (le_max_right _ _) hc2
  obtain ⟨e, he⟩ : ∃ e, c.1 = 2 * cst.M + e := ⟨c.1 - 2 * cst.M, by omega⟩
  have he1 : 1 ≤ e := by omega
  have hκ' : κ ∈ prinCong _ P.1 (2 * cst.M + e) := he ▸ hκ
  have hκi : κ⁻¹ ∈ prinCong _ P.1 (2 * cst.M + e) := inv_mem hκ'
  by_cases hS : SuppQ P.1 cst.M y
  · choose z hz ez using fun s l => move_small hκ' hS s l
    have hS' : SuppQ P.1 cst.M (κ.1.toLinearMap ∘ₗ y) := suppQ_move hκ' hS
    have hpw : (qOf P.1 : X.E) ^ (cst.M + e) = (qOf P.1 : X.E) * (qOf P.1 : X.E) ^ (cst.M + e - 1) := by
      rw [← pow_succ']; congr 1; omega
    unfold locTop
    congr 1
    · unfold PhiTop
      rw [if_neg hP]
      apply phiQ_congr_of_entB_congr
      · intro p p'
        rw [entB_topQ hm, entB_topQ hm]
        split_ifs with h
        · refine ⟨(qOf P.1 : X.E) ^ (cst.M + e - 1) * z ⟨p', h.2⟩ (Br.iC (N_m_succ R) ⟨p, h.1⟩),
            (intAt_pow hqI _).mul (hz _ _), ?_⟩
          rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ez, hpw]
          ring
        · exact ⟨0, intAt_zero, by simp⟩
      · intro p p' hp
        rw [entB_topQ hm, dif_neg]
        · exact intAt_zero
        · intro h; exact hp ⟨by have := h.1; omega, by have := h.2; omega⟩
    · unfold ftY
      rw [if_neg hP, if_neg hP]
      have hA : ∀ i : Fin (R.N (m2 + 1)), IntAt P.1 ((qOf P.1 : X.E) ^ cst.M *
          (atNL X.E (R.N R.m) (R.N R.m - 1) ∘ₗ y) (Pi.single i 1)) := by
        intro i; rw [LinearMap.comp_apply, atNL_last]; exact (hS i).2
      have hA' : ∀ i : Fin (R.N (m2 + 1)), IntAt P.1 ((qOf P.1 : X.E) ^ cst.M *
          (atNL X.E (R.N R.m) (R.N R.m - 1) ∘ₗ (κ.1.toLinearMap ∘ₗ y)) (Pi.single i 1)) := by
        intro i; rw [LinearMap.comp_apply, atNL_last]; exact (hS' i).2
      rw [if_pos hA, if_pos hA']
      congr 1
      have hsum : (atNL X.E (R.N R.m) (R.N R.m - 1) ∘ₗ (κ.1.toLinearMap ∘ₗ y)) y' =
          (atNL X.E (R.N R.m) (R.N R.m - 1) ∘ₗ y) y' +
            ∑ j, ((qOf P.1 : X.E) ^ cst.M * y' j) * ((qOf P.1 : X.E) ^ e * z j (Br.iL (N_m_succ R))) := by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, atNL_last]
        rw [show κ.1 (y y') = (κ.1.toLinearMap ∘ₗ y) y' from rfl, apply_eq_sum (κ.1.toLinearMap ∘ₗ y) y',
          apply_eq_sum y y' (Br.iL (N_m_succ R)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [ez]
        ring
      have hepsI : IntAt P.1 (epsSg : X.E) := by
        simp only [epsSg]; push_cast; exact intAt_neg intAt_one
      have hBI : IntAt P.1 (∑ j, ((qOf P.1 : X.E) ^ cst.M * y' j) * ((qOf P.1 : X.E) ^ e * z j (Br.iL (N_m_succ R)))) :=
        intAt_sum _ fun j _ => (hy' j).mul ((intAt_pow hqI _).mul (hz _ _))
      have hD' := hD
      have hAD : IntAt P.1 ((qOf P.1 : X.E) ^ cst.D P * ((epsSg : X.E) * (atNL X.E (R.N R.m) (R.N R.m - 1) ∘ₗ y) y')) := by
        have e2 : (qOf P.1 : X.E) ^ cst.D P * ((epsSg : X.E) * (atNL X.E (R.N R.m) (R.N R.m - 1) ∘ₗ y) y') =
            (qOf P.1 : X.E) ^ (cst.D P - 2 * cst.M) * (epsSg : X.E) *
              ∑ j, ((qOf P.1 : X.E) ^ cst.M * y' j) * ((qOf P.1 : X.E) ^ cst.M * y (Pi.single j 1) (Br.iL (N_m_succ R))) := by
          rw [LinearMap.comp_apply, atNL_last, apply_eq_sum y y', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have : cst.D P = (cst.D P - 2 * cst.M) + cst.M + cst.M := by omega
          conv_lhs => rw [this]
          ring
        rw [e2]
        exact ((intAt_pow hqI _).mul hepsI).mul (intAt_sum _ fun j _ => (hy' j).mul (hS j).2)
      rw [hsum, mul_add, hc.psi_add P _ _ hAD ((intAt_pow hqI _).mul (hepsI.mul hBI)),
        hc.psi_int P _ (hepsI.mul hBI), mul_one]
  · have h1 : locTop Ch sel mu cst m2 P y y' = 0 := by
      by_contra h; exact hS (suppQ_of_ne hm hP h)
    have h2 : locTop Ch sel mu cst m2 P (κ.1.toLinearMap ∘ₗ y) y' = 0 := by
      by_contra h
      have h3 := suppQ_move hκi (suppQ_of_ne hm hP h)
      have hh : (κ⁻¹).1 * κ.1 = 1 := by rw [← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one]
      have e3 : (κ⁻¹).1.toLinearMap ∘ₗ (κ.1.toLinearMap ∘ₗ y) = y := by
        apply LinearMap.ext
        intro v
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [← LinearEquiv.mul_apply, hh]
        rfl
      rw [e3] at h3
      exact hS h3
    rw [h1, h2]
end GlobalTheory.TopStep.Model
