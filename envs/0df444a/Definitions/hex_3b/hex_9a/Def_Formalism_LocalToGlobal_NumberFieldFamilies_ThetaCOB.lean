-- Prove2me | Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:44:53.867057+00:00
-- url     : https://prove2.me/theorems/3b9a4708-8fdf-57e6-a9d6-c276f7e7e9f8
-- title:
--   Theta COB
-- statement:
--   Definitions and structural lemmas for Theta COB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCOB.lean

import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
namespace Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] (V : HSpace E) (δ : E) (hδ : star δ = -δ) (hδ0 : δ ≠ 0)
include hδ hδ0 in
theorem aniso_ex (W : Submodule E V.V) (hW : ∀ y ∈ W, (∀ z ∈ W, V.hT y z = 0) → y = 0) (hne : W ≠ ⊥) :
    ∃ x ∈ W, V.hT x x ≠ 0 := by
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_contra hall
  push_neg at hall
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ W, V.hT y z ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (hW y hy h)
  have q0 : V.hT (y + z) (y + z) = V.hT y y + V.hT y z + V.hT z y + V.hT z z := by
    simp only [map_add, LinearMap.add_apply]; ring
  have q1 : V.hT (y + δ • z) (y + δ • z) = V.hT y y + δ * V.hT y z + star δ * V.hT z y + star δ * δ * V.hT z z := by
    simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, starRingEnd_apply,
      RingHom.id_apply]
    ring
  have s : V.hT z y = star (V.hT y z) := (V.herm.eq y z).symm
  rw [hall (y + z) (W.add_mem hy hz), hall y hy, hall z hz, s] at q0
  rw [hall (y + δ • z) (W.add_mem hy (W.smul_mem δ hz)), hall y hy, hall z hz, s, hδ] at q1
  have h2 : δ * (V.hT y z - star (V.hT y z)) = 0 := by linear_combination -q1
  have h3 := (mul_eq_zero.1 h2).resolve_left hδ0
  have h4 : (2 : E) * V.hT y z = 0 := by linear_combination -q0 + h3
  exact hz0 ((mul_eq_zero.1 h4).resolve_left two_ne_zero)
include hδ hδ0 in
theorem orth_ex : ∀ (n : ℕ) (W : Submodule E V.V), Module.finrank E W = n →
    (∀ y ∈ W, (∀ z ∈ W, V.hT y z = 0) → y = 0) →
    ∃ v : Fin n → V.V, (∀ i, v i ∈ W) ∧ (∀ i j, i ≠ j → V.hT (v i) (v j) = 0) ∧ ∀ i, V.hT (v i) (v i) ≠ 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro W hn hW
    obtain ⟨x, hx, hxx⟩ := aniso_ex V δ hδ hδ0 W hW (fun h => by rw [h, finrank_bot] at hn; omega)
    let W' : Submodule E V.V := W ⊓ LinearMap.ker (V.hT x)
    have hdec : ∀ w ∈ W, ∃ c : E, w - c • x ∈ W' := fun w hw => ⟨V.hT x w / V.hT x x, W.sub_mem hw (W.smul_mem _ hx), by
      show V.hT x (w - (V.hT x w / V.hT x x) • x) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hxx, sub_self]⟩
    have hr : Module.finrank E W' = n := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span E {x}) W'
      have h2 : Submodule.span E {x} ⊔ W' = W := le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
        inf_le_left) fun w hw => by
          obtain ⟨c, hc⟩ := hdec w hw
          have := Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x)) hc
          rwa [add_sub_cancel] at this
      have h3 : Submodule.span E {x} ⊓ W' = ⊥ := by
        rw [eq_bot_iff]
        rintro y ⟨hy1, -, hy2⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy1
        have : c * V.hT x x = 0 := by
          have h5 : V.hT x (c • x) = 0 := hy2
          rwa [map_smul, smul_eq_mul] at h5
        rw [(mul_eq_zero.1 this).resolve_right hxx, zero_smul]
        exact zero_mem _
      have hx0 : x ≠ 0 := fun h => hxx (by simp [h])
      rw [h2, h3, finrank_bot, finrank_span_singleton hx0] at h1
      omega
    obtain ⟨v, a, b, c⟩ := ih W' hr fun y hy hz => hW y hy.1 fun w hw => by
      obtain ⟨c, hc⟩ := hdec w hw
      have e : w = c • x + (w - c • x) := by abel
      rw [e, map_add, map_smul, hz _ hc, add_zero, smul_eq_mul]
      have : V.hT y x = 0 := by rw [← V.herm.eq]; rw [show V.hT x y = 0 from hy.2, map_zero]
      rw [this, mul_zero]
    refine ⟨Fin.cons x v, fun i => Fin.cases hx (fun i => (a i).1) i, fun i j hij => ?_, fun i => Fin.cases hxx (fun i => c i) i⟩
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) (fun j _ => ?_) j) (fun i => Fin.cases (fun _ => ?_)
      (fun j h => b i j fun e => h (by rw [e])) j) i hij
    · exact (a j).2
    · show V.hT (v i) x = 0
      rw [← V.herm.eq, show V.hT x (v i) = 0 from (a i).2, map_zero]
theorem orth_indep {n : ℕ} (v : Fin n → V.V) (h1 : ∀ i j, i ≠ j → V.hT (v i) (v j) = 0) (h2 : ∀ i, V.hT (v i) (v i) ≠ 0) :
    LinearIndependent E v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have e := congrArg (V.hT (v j)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single j (fun i _ h => by rw [map_smul, h1 j i (Ne.symm h), smul_zero])
    (fun h => absurd (Finset.mem_univ j) h), map_smul, smul_eq_mul] at e
  exact (mul_eq_zero.1 e).resolve_right (h2 j)
end Gen
variable {D : D7}
theorem sd_star (D : D7) : star D.host.sqrtMinusD = -D.host.sqrtMinusD := by
  apply D.host.φ₀.injective
  have h : D.host.φ₀ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := D.host.φ₀_mem
  rw [emb_star, map_neg, h, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
theorem sd_ne (D : D7) : D.host.sqrtMinusD ≠ 0 := by
  intro h0
  have h : D.host.φ₀ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := D.host.φ₀_mem
  rw [h0, map_zero] at h
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2
    (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero D.host.hyp.2.1.ne_zero))).ne') h.symm
theorem orth_basis (V : HSp D) : ∃ v : Fin V.rank → V.V, LinearIndependent D.host.E v ∧
    (∀ i j, i ≠ j → V.hT (v i) (v j) = 0) ∧ ∀ i, V.hT (v i) (v i) ≠ 0 := by
  obtain ⟨v, -, b, c⟩ := orth_ex V D.host.sqrtMinusD (sd_star D) (sd_ne D) V.rank ⊤
    (by rw [finrank_top, V.rank_eq]) fun y _ h => V.nondeg.1 y fun z => h z trivial
  exact ⟨v, orth_indep V v b c, b, c⟩
def basC (V : HSp D) : Matrix (Fin V.rank) (Fin V.rank) D.host.E := fun i k => V.frame.repr ((orth_basis V).choose k) i
def lenAt (V : HSp D) (τ : D.what₂.Tau) (i : Fin V.rank) : ℝ := (tauE D τ (V.hT ((orth_basis V).choose i) ((orth_basis V).choose i))).re
end Formalism.L2.Fam.ThC
end


