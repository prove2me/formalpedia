-- Prove2me | solution 1 for GlobalTheory.LoopC.GramSize.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:04:01.250523+00:00
-- url     : https://prove2.me/submissions/51a6808a-03aa-4106-9dfe-57e7d159f4dd

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq
import Theorems.hex_87.hex_b0.Thm_GlobalTheory_LoopC_GramSize_cell_minor_le
import Theorems.hex_da.hex_88.Thm_GlobalTheory_LoopC_GramSize_lead_zequiv
import Theorems.hex_b9.hex_41.Thm_GlobalTheory_LoopC_GramSize_zequiv_refl
import Theorems.hex_15.hex_5a.Thm_P2M_GlobalTheory_LoopC_GramSize_one_le_prod___e9b4243aa4d4
import Theorems.hex_7b.hex_0b.Thm_GlobalTheory_LoopC_GramSize_one_le_locSize
import Theorems.hex_81.hex_14.Thm_GlobalTheory_LoopC_GramSize_lead_le
import Theorems.hex_d5.hex_ee.Thm_GlobalTheory_LoopC_GramSize_prod_le_HH
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopC.GramSize
section Alg
variable {K : Type} [Field K] {N n : ℕ}
end Alg
private theorem exists_ne_zero_smul_mem_of_mem_span' (C CT m : ℝ) (hC : 2 * |CT| + 3 ≤ C) (hm : 1 ≤ m) :
    2 * ((C + 1) * m ^ 2) + 4 * |CT| * m ≤ 2 * C ^ 2 * m ^ 3 := by
  have ha := abs_nonneg CT
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hm3 : m ^ 2 ≤ m ^ 3 := by nlinarith
  have h1 : 2 * (C + 1) + 4 * |CT| ≤ 2 * C ^ 2 := by nlinarith
  calc 2 * ((C + 1) * m ^ 2) + 4 * |CT| * m ≤ 2 * (C + 1) * m ^ 2 + 4 * |CT| * m ^ 2 := by nlinarith
    _ = (2 * (C + 1) + 4 * |CT|) * m ^ 2 := by ring
    _ ≤ 2 * C ^ 2 * m ^ 2 := by nlinarith
    _ ≤ 2 * C ^ 2 * m ^ 3 := by nlinarith
private theorem main_lemma_2 {b : ℝ} (hb : 1 ≤ b) (y : ℝ) : (b ^ y) ^ 2 = b ^ (2 * y) := by
  rw [sq, ← Real.rpow_add (by linarith : (0 : ℝ) < b), two_mul]
end GlobalTheory.LoopC.GramSize
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize
namespace GlobalTheory.LoopC.GramSize
theorem _root_.solution : ∀ Cg cb Cu cT CT C0 A : ℝ, ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl : ℝ), 1 ≤ Cl → Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A → ∀ (F0 : Fb D u) (Λ : LatV D), IsBase D u F0 → IsRowLat D F0 Λ → ∀ (Z : GramM D) (F' : FlagU D u'), RelZ D Z → IsTermF D Λ (lf D F0) F' → ZEquiv (ZhatL (lf D F0) F') Z → ∃ Z₁, ZEquiv Z Z₁ ∧ QOK D u u' Z₁ (HHZ D large₂.sc.b C Z ^ 2) := by
  intro Cg cb Cu cT CT C0 A
  refine ⟨2 * |CT| + 3, ?_⟩
  intro C hC D large₂ u u' C' Cl hCl hH F0 Λ _ _ Z F' hRel hT hZ
  obtain ⟨-, -, -, hm, hrd1, hstar, -⟩ := GlobalTheory.real_places_facts D
  obtain ⟨⟨hS0, -, -⟩, hSt, -⟩ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlog, -, -, -, -, -, -, -, -, -, -, -, hTr, -, -⟩ := hS0
  obtain ⟨-, -, -, hT3, hT3', -⟩ := hSt
  obtain ⟨⟨-, -, hG0⟩, -⟩ := hT
  have hCa : 0 ≤ |CT| := abs_nonneg CT
  have hC0 : 0 ≤ C := by linarith
  have hL0 : 0 ≤ large₂.sc.L := Real.rpow_nonneg (by linarith [large₂.sc.one_lt_alt]) _
  have hb1 : 1 ≤ large₂.sc.b := Real.one_le_exp hL0
  have hb0 : (0 : ℝ) ≤ large₂.sc.b := by linarith
  have hrdb : D.host.rdE ≤ large₂.sc.b := by
    have h0 : 0 < D.host.rdE := by linarith
    have h1 : Real.log D.host.rdE ≤ large₂.sc.L := le_trans hlog (div_le_self hL0 hCl)
    exact (Real.log_le_iff_le_exp h0).1 h1
  have hmN : 1 ≤ D.R.m := by omega
  have hm1 : (1 : ℝ) ≤ (D.R.m : ℝ) := by exact_mod_cast hmN
  have hmr : 2 * (D.R.rS : ℝ) ≤ (D.R.m : ℝ) := by
    have : 2 * D.R.rS ≤ D.R.m := by omega
    exact_mod_cast this
  have hsz : 1 ≤ sizeZ D large₂.sc.b C Z :=
    one_le_prod'' Finset.univ (fun τ => locSize D large₂.sc.b C Z τ) (fun τ _ => one_le_locSize D _ _ Z τ)
  have hHb : 1 ≤ (large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (C * (D.R.m : ℝ)) :=
    Real.one_le_rpow (Real.one_le_rpow hb1 (by positivity)) (by positivity)
  have hHH : 1 ≤ HHZ D large₂.sc.b C Z := one_le_mul_of_one_le_of_one_le hHb (one_le_pow₀ hsz)
  have hHH2 : HHZ D large₂.sc.b C Z ≤ HHZ D large₂.sc.b C Z ^ 2 := le_self_pow₀ hHH (by norm_num)
  have hB : ∀ τ l, l ≤ D.R.rS + 1 → ‖embS D τ (leadMinorE Z l)‖ ≤
      large₂.sc.b ^ ((C + 1) * (D.R.m : ℝ) ^ 2) * locSize D large₂.sc.b C Z τ :=
    fun τ l hl => lead_le D large₂.sc.b C hb1 hC0 hrdb Z τ l hl
  have hx := exists_ne_zero_smul_mem_of_mem_span' C CT (D.R.m : ℝ) hC hm1
  refine ⟨Z, zequiv_refl Z, one_le_pow₀ hHH, ?_, ?_, ?_, ?_⟩
  ·
    have e1 : D.host.rdE ^ (2 * D.R.f * D.R.rS) ≤ large₂.sc.b ^ ((2 * D.R.f * D.R.rS : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith) hrdb _
    have e2 : large₂.sc.b ^ ((2 * D.R.f * D.R.rS : ℕ) : ℝ) ≤
        (large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (C * (D.R.m : ℝ)) := by
      rw [← Real.rpow_mul hb0]
      apply Real.rpow_le_rpow_of_exponent_le hb1
      have hf : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
      have hC2 : 1 ≤ C ^ 2 := by nlinarith
      have hm3' : (D.R.m : ℝ) ≤ (D.R.m : ℝ) ^ 3 := by nlinarith
      have hm3 : (D.R.m : ℝ) ≤ C ^ 2 * (D.R.m : ℝ) ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right hC2 (by positivity : (0 : ℝ) ≤ (D.R.m : ℝ) ^ 3)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hmr hf, mul_le_mul_of_nonneg_right hm3 hf]
    have e3 : (large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (C * (D.R.m : ℝ)) ≤ HHZ D large₂.sc.b C Z := by
      unfold HHZ
      exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hsz)
    exact e1.trans (e2.trans (e3.trans hHH2))
  ·
    obtain ⟨p, hp⟩ := hRel
    obtain ⟨b₀, l, hl, hne, hle⟩ := cell_minor_le Z p hp
    refine ⟨b₀, hne, ?_⟩
    refine prod_le_HH D large₂.sc.b C (2 * ((C + 1) * (D.R.m : ℝ) ^ 2)) hb1 Z
      (by have hcm := mul_nonneg hCa (le_trans zero_le_one hm1); linarith)
      (fun τ => ‖embS D τ (rowMinor D Z b₀)‖ ^ 2) (fun τ => by positivity) (fun τ => ?_)
    have h1 : ‖embS D τ (rowMinor D Z b₀)‖ ≤
        large₂.sc.b ^ ((C + 1) * (D.R.m : ℝ) ^ 2) * locSize D large₂.sc.b C Z τ :=
      (hle (embS D τ)).trans (max_le (hB τ l (by omega)) (hB τ _ le_rfl))
    calc ‖embS D τ (rowMinor D Z b₀)‖ ^ 2
        ≤ (large₂.sc.b ^ ((C + 1) * (D.R.m : ℝ) ^ 2) * locSize D large₂.sc.b C Z τ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = large₂.sc.b ^ (2 * ((C + 1) * (D.R.m : ℝ) ^ 2)) * locSize D large₂.sc.b C Z τ ^ 2 := by
          rw [mul_pow, main_lemma_2 hb1]
  ·
    unfold Gmat
    rw [lead_zequiv hZ, lead_zequiv hZ]
    exact hG0
  ·
    have hTu : ∀ v : D.what₂.Word, (3 : ℝ) ≤ (Tu D v : ℝ) → (Tu D v : ℝ) ≤ large₂.sc.b ^ (|CT| * (D.R.m : ℝ)) := by
      intro v _
      refine le_trans (hTr v).2 (Real.rpow_le_rpow_of_exponent_le hb1 ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self CT) (by positivity)
    have t1 : (3 : ℝ) ≤ (Tu D u : ℝ) := by exact_mod_cast hT3
    have t2 : (3 : ℝ) ≤ (Tu D u' : ℝ) := by exact_mod_cast hT3'
    have hT1 := hTu u t1
    have hT2 := hTu u' t2
    refine prod_le_HH D large₂.sc.b C (2 * ((C + 1) * (D.R.m : ℝ) ^ 2) + 4 * |CT| * (D.R.m : ℝ)) hb1 Z hx
      (fun τ => ‖embS D τ (Gmat D ((Tu D u : ℕ) : D.host.E) ((Tu D u' : ℕ) : D.host.E) Z)‖)
      (fun τ => norm_nonneg _) (fun τ => ?_)
    set B := large₂.sc.b ^ ((C + 1) * (D.R.m : ℝ) ^ 2) * locSize D large₂.sc.b C Z τ with hBdef
    have h1 := hB τ (D.R.rS + 1) le_rfl
    have h2 := hB τ D.R.rS (by omega)
    have hst : ∀ a : D.host.E, ‖embS D τ (star a)‖ = ‖embS D τ a‖ := fun a => by
      rw [hstar, Complex.norm_conj]
    have hG : ‖embS D τ (Gmat D ((Tu D u : ℕ) : D.host.E) ((Tu D u' : ℕ) : D.host.E) Z)‖ ≤
        ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖ * ‖embS D τ (leadMinorE Z (D.R.rS + 1))‖ +
        ((Tu D u : ℝ) * (Tu D u' : ℝ)) *
          (‖embS D τ (leadMinorE Z D.R.rS)‖ * ‖embS D τ (leadMinorE Z D.R.rS)‖) := by
      unfold Gmat
      simp only [map_sub, map_mul]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, map_natCast, Complex.norm_natCast, hst, le_refl]
    have hn1 := norm_nonneg (embS D τ (leadMinorE Z (D.R.rS + 1)))
    have hn2 := norm_nonneg (embS D τ (leadMinorE Z D.R.rS))
    have hTT : (1 : ℝ) + (Tu D u : ℝ) * (Tu D u' : ℝ) ≤ ((Tu D u : ℝ) * (Tu D u' : ℝ)) ^ 2 := by
      have h9 : (9 : ℝ) ≤ (Tu D u : ℝ) * (Tu D u' : ℝ) := by
        nlinarith [mul_le_mul t1 t2 (by norm_num) (by linarith)]
      nlinarith [h9]
    have hTT2 : ((Tu D u : ℝ) * (Tu D u' : ℝ)) ^ 2 ≤ large₂.sc.b ^ (4 * |CT| * (D.R.m : ℝ)) := by
      have e : large₂.sc.b ^ (4 * |CT| * (D.R.m : ℝ)) = ((large₂.sc.b ^ (|CT| * (D.R.m : ℝ))) ^ 2) ^ 2 := by
        rw [main_lemma_2 hb1, main_lemma_2 hb1]; ring_nf
      rw [e]
      have hp : 0 ≤ (Tu D u : ℝ) * (Tu D u' : ℝ) := by positivity
      refine pow_le_pow_left₀ hp ?_ 2
      rw [sq]
      exact mul_le_mul hT1 hT2 (by positivity) (by positivity)
    have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hb0 _) (le_trans zero_le_one (one_le_locSize D _ _ Z τ))
    calc ‖embS D τ (Gmat D ((Tu D u : ℕ) : D.host.E) ((Tu D u' : ℕ) : D.host.E) Z)‖
        ≤ B * B + ((Tu D u : ℝ) * (Tu D u' : ℝ)) * (B * B) := by
          refine hG.trans (add_le_add (mul_le_mul h1 h1 hn1 hB0) ?_)
          exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h2 hn2 hB0) (by positivity)
      _ = (1 + (Tu D u : ℝ) * (Tu D u' : ℝ)) * B ^ 2 := by ring
      _ ≤ large₂.sc.b ^ (4 * |CT| * (D.R.m : ℝ)) * B ^ 2 :=
          mul_le_mul_of_nonneg_right (hTT.trans hTT2) (by positivity)
      _ = large₂.sc.b ^ (2 * ((C + 1) * (D.R.m : ℝ) ^ 2) + 4 * |CT| * (D.R.m : ℝ)) *
            locSize D large₂.sc.b C Z τ ^ 2 := by
          rw [hBdef, mul_pow, main_lemma_2 hb1, ← mul_assoc, ← Real.rpow_add (by linarith), add_comm]
end GlobalTheory.LoopC.GramSize
