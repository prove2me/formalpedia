-- Prove2me | solution 1 for GlobalTheory.FinGL.RootExchange.nPos_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:22:33.471125+00:00
-- url     : https://prove2.me/submissions/ca4f8714-83ac-4b41-bd45-2d3dfe27f5c1

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
import Theorems.hex_e4.hex_f1.Thm_GlobalTheory_FinGL_RootExchange_finrank_eig_le
import Theorems.hex_19.hex_46.Thm_GlobalTheory_FinGL_RootExchange_finrank_eig_conj
import Theorems.hex_0f.hex_a3.Thm_GlobalTheory_FinGL_RootExchange_exists_perm
import Theorems.hex_dd.hex_61.Thm_GlobalTheory_FinGL_RootExchange_mem_unipSym_iff
import Theorems.hex_e1.hex_b7.Thm_GlobalTheory_FinGL_RootExchange_mem_conj_iff
import Theorems.hex_80.hex_78.Thm_GlobalTheory_FinGL_RootExchange_edgeSum_conj
import Theorems.hex_e7.hex_9e.Thm_GlobalTheory_FinGL_RootExchange_chi_mul
import Theorems.hex_bf.hex_50.Thm_GlobalTheory_FinGL_RootExchange_conj_elem_mem_unip
import Theorems.hex_6b.hex_67.Thm_GlobalTheory_FinGL_RootExchange_conj_elem_zero
import Theorems.hex_af.hex_58.Thm_GlobalTheory_FinGL_RootExchange_edgeSum_conj_elem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.RootExchange
theorem _root_.solution (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (r : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (τ : Representation ℂ (GL (Fin r) F) V) (ρ k : ℕ)
    (hr : ρ + k + 2 ≤ r) : nPos ψ τ ρ k = nPos ψ τ (ρ + 1) k := by
  classical
  have h : ρ + k < r := by omega
  obtain ⟨w, hw⟩ := exists_perm (F := F) (cyc ρ k h)
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.1 hψ
  let A : Subgroup (GL (Fin r) F) := (unipSym F r ρ k).comap (MulAut.conj w⁻¹).toMonoidHom
  have hA0 : ∀ g, g ∈ A ↔ w⁻¹ * g * w ∈ unipSym F r ρ k := fun g => by simp [A]
  have hA : ∀ g, g ∈ A ↔ g ∈ unip F r ∧ ∀ i j : Fin r, i.val = ρ → ρ < j.val → j.val ≤ ρ + k →
      (g : Matrix (Fin r) (Fin r) F) i j = 0 := fun g => (hA0 g).trans (mem_conj_iff h (hw g))
  have hE : ∀ g : GL (Fin r) F, edgeSum (symEdge ρ k) (w⁻¹ * g * w) = edgeSum (symEdge (ρ + 1) k) g :=
    fun g => edgeSum_conj h (hw g)
  let χ : GL (Fin r) F → ℂ := fun g => ψ (edgeSum (symEdge (ρ + 1) k) g)
  have hχA : ∀ x ∈ A, ∀ y ∈ A, χ (x * y) = χ x * χ y := by
    intro x hx y hy
    simp only [χ, ← hE]
    rw [← chi_mul ψ ρ k ((hA0 x).1 hx) ((hA0 y).1 hy)]
    congr 2
    group
  have hχB : ∀ x ∈ unipSym F r (ρ + 1) k, ∀ y ∈ unipSym F r (ρ + 1) k, χ (x * y) = χ x * χ y :=
    fun x hx y hy => chi_mul ψ (ρ + 1) k hx hy
  have hχ1 : χ 1 = 1 := by
    have : edgeSum (symEdge (ρ + 1) k) (1 : GL (Fin r) F) = 0 :=
      congrArg Multiplicative.toAdd (symHom F r (ρ + 1) k).map_one
    simp only [χ, this, AddChar.map_zero_eq_one]
  let a : Fin r := ⟨ρ, by omega⟩
  let c : Fin r := ⟨ρ + k + 1, by omega⟩
  have ha : a.val = ρ := rfl
  have hc : c.val = ρ + k + 1 := rfl
  have triv : ∀ x : GL (Fin r) F, x = 1⁻¹ * x * 1 := fun x => by simp
  unfold nPos
  rw [finrank_eig_conj τ _ (A : Set (GL (Fin r) F)) _ χ w hA0 (fun g => by simp only [χ, hE])]
  refine le_antisymm (finrank_eig_le τ _ _ χ hχA hχB hχ1 fun b hb hbA => ?_)
    (finrank_eig_le τ _ _ χ hχB hχA hχ1 fun b hb hbB => ?_)
  · have hu : b ∈ unip F r := hb.1
    have h1 : b⁻¹ ∉ A := fun e => hbA (by simpa using A.inv_mem e)
    rw [hA] at h1
    push Not at h1
    obtain ⟨i, j, hi, hj1, hj2, hne⟩ := h1 ((unip F r).inv_mem hu)
    obtain rfl : i = a := Fin.ext hi
    have hjc : j ≠ c := fun e => by rw [e] at hj2; omega
    have hmem : ∀ (s : F) (g : GL (Fin r) F), g ∈ unip F r → g⁻¹ * elem hjc s * g ∈ A := fun s g hg =>
      (hA _).2 ⟨conj_elem_mem_unip hjc (by omega) s hg, fun i l _ _ _ =>
        conj_elem_zero hjc s hg (by omega) (by omega)⟩
    refine ⟨elem hjc ((((b⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) a j)⁻¹ * t), ?_, hmem _ _ hu, ?_⟩
    · rw [triv (elem _ _)]
      exact hmem _ _ (unip F r).one_mem
    · conv_rhs => rw [triv (elem _ _)]
      simp only [χ]
      rw [edgeSum_conj_elem ha hc hjc (by omega) _ hu, edgeSum_conj_elem ha hc hjc (by omega) _ (unip F r).one_mem,
        unip_diag hu, mul_one, mul_inv_cancel_left₀ hne, inv_one, Units.val_one,
        Matrix.one_apply_ne (fun e : a = j => by rw [← e] at hj1; omega), zero_mul, zero_mul, AddChar.map_zero_eq_one]
      exact ht
  · have hu : b ∈ unip F r := ((hA b).1 hb).1
    rw [mem_unipSym_iff] at hbB
    push Not at hbB
    obtain ⟨j, l, hj1, hj2, hl, hne⟩ := hbB hu
    obtain rfl : l = c := Fin.ext (by omega)
    have haj : a ≠ j := fun e => by rw [← e] at hj1; omega
    have hmem : ∀ (s : F) (g : GL (Fin r) F), g ∈ unip F r → g⁻¹ * elem haj s * g ∈ unipSym F r (ρ + 1) k :=
      fun s g hg => ⟨conj_elem_mem_unip haj (by omega) s hg, fun i l _ _ _ =>
        conj_elem_zero haj s hg (by omega) (by omega)⟩
    refine ⟨elem haj (t * ((b : Matrix (Fin r) (Fin r) F) j c)⁻¹), ?_, hmem _ _ hu, ?_⟩
    · rw [triv (elem _ _)]
      exact hmem _ _ (unip F r).one_mem
    · conv_rhs => rw [triv (elem _ _)]
      simp only [χ]
      rw [edgeSum_conj_elem ha hc haj (by omega) _ hu, edgeSum_conj_elem ha hc haj (by omega) _ (unip F r).one_mem,
        unip_diag ((unip F r).inv_mem hu), one_mul, inv_mul_cancel_right₀ hne, Units.val_one,
        Matrix.one_apply_ne (fun e : j = c => by rw [e] at hj2; omega), mul_zero, AddChar.map_zero_eq_one]
      exact ht
end GlobalTheory.FinGL.RootExchange
