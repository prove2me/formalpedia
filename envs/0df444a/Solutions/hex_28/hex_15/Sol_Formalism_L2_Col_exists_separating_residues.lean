-- Prove2me | solution 1 for Formalism.L2.Col.exists_separating_residues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:46:51.963549+00:00
-- url     : https://prove2.me/submissions/8aea2f37-33dd-4542-9f36-586e7c6a9015

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_15.hex_8b.Thm_Formalism_L2_Col_normOne_integer_is_torsion
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) (w : HeightOneSpectrum (𝓞 E))
    (r : ℕ) (hcard : r * Nat.card (NumberField.Units.torsion E) < Nat.card (𝓞 E ⧸ w.asIdeal)) :
    ∃ c : ℕ → 𝓞 E, (∀ i < r, c i ∉ w.asIdeal) ∧
      ∀ i i', i < r → i' < r → ∀ z : 𝓞 E, star ((z : 𝓞 E) : E) * ((z : 𝓞 E) : E) = 1 →
        c i' - z * c i ∈ w.asIdeal → i' = i := by
  classical
  set Q := 𝓞 E ⧸ w.asIdeal
  set red : NumberField.Units.torsion E → Q := fun ζ => Ideal.Quotient.mk w.asIdeal ((ζ : (𝓞 E)ˣ) : 𝓞 E)
  have hfin : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite Q
  have hQ : Nat.card Q = Fintype.card Q := Nat.card_eq_fintype_card
  have hμ : Nat.card (NumberField.Units.torsion E) = Fintype.card (NumberField.Units.torsion E) := Nat.card_eq_fintype_card
  have hμ1 : 1 ≤ Fintype.card (NumberField.Units.torsion E) := Fintype.card_pos
  have step : ∀ k, k ≤ r → ∃ x : ℕ → Q, (∀ i < k, x i ≠ 0) ∧
      ∀ i i' (ζ : NumberField.Units.torsion E), i < k → i' < k → x i' = red ζ * x i → i' = i := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hx0, hx⟩ := ih (by omega)
      let F : Finset Q := insert 0 ((Finset.range k ×ˢ (Finset.univ : Finset (NumberField.Units.torsion E))).image
        fun p => red p.2 * x p.1)
      have hF : F.card < Fintype.card Q := by
        have h1 : F.card ≤ 1 + k * Fintype.card (NumberField.Units.torsion E) := by
          have h3 := Finset.card_insert_le (0 : Q) ((Finset.range k ×ˢ (Finset.univ : Finset (NumberField.Units.torsion E))).image
            fun p => red p.2 * x p.1)
          have h4 := Finset.card_image_le (s := Finset.range k ×ˢ (Finset.univ : Finset (NumberField.Units.torsion E)))
            (f := fun p => red p.2 * x p.1)
          rw [Finset.card_product, Finset.card_range, Finset.card_univ] at h4
          show (insert 0 _ : Finset Q).card ≤ _
          omega
        have h2 : k * Fintype.card (NumberField.Units.torsion E) + Fintype.card (NumberField.Units.torsion E) ≤
            r * Fintype.card (NumberField.Units.torsion E) := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hk
        rw [← hQ]
        rw [hμ] at hcard
        omega
      obtain ⟨y, hy⟩ : ∃ y : Q, y ∉ F := by
        by_contra hc
        push Not at hc
        have : (Finset.univ : Finset Q) ⊆ F := fun y _ => hc y
        have := Finset.card_le_card this
        rw [Finset.card_univ] at this
        omega
      have hy0 : y ≠ 0 := fun h => hy (h ▸ Finset.mem_insert_self _ _)
      have hyF : ∀ i < k, ∀ ζ, y ≠ red ζ * x i := fun i hi ζ h => hy (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(i, ζ), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_univ _⟩, h.symm⟩))
      refine ⟨fun i => if i = k then y else x i, fun i hi => ?_, fun i i' ζ hi hi' e => ?_⟩
      · dsimp only
        by_cases hik : i = k
        · rw [if_pos hik]
          exact hy0
        · rw [if_neg hik]
          exact hx0 i (by omega)
      · dsimp only at e
        by_cases hik : i = k <;> by_cases hik' : i' = k
        · rw [hik, hik']
        · rw [if_pos hik, if_neg hik'] at e
          exfalso
          have hrinv : red ζ⁻¹ * red ζ = 1 := by
            simp only [red]
            rw [← map_mul, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one, map_one]
          exact hyF i' (by omega) ζ⁻¹ (by rw [e, ← mul_assoc, hrinv, one_mul])
        · rw [if_neg hik, if_pos hik'] at e
          exact absurd e (hyF i (by omega) ζ)
        · rw [if_neg hik, if_neg hik'] at e
          exact hx i i' ζ (by omega) (by omega) e
  obtain ⟨x, hx0, hx⟩ := step r le_rfl
  choose c hc using fun i => Ideal.Quotient.mk_surjective (I := w.asIdeal) (x i)
  refine ⟨c, fun i hi h0 => hx0 i hi (by rw [← hc i]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h0),
    fun i i' hi hi' z hz hm => ?_⟩
  obtain ⟨ζ, hζ⟩ := normOne_integer_is_torsion hconj hz
  refine hx i i' ζ hi hi' ?_
  have h1 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [map_sub, map_mul, hc, hc, ← hζ] at h1
  exact sub_eq_zero.mp h1
end Formalism.L2.Col
