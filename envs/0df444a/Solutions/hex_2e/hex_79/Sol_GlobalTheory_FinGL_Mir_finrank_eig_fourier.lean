-- Prove2me | solution 1 for GlobalTheory.FinGL.Mir.finrank_eig_fourier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:46:57.279443+00:00
-- url     : https://prove2.me/submissions/d26c7144-5b76-4286-8d3d-30d0d729cf7a

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Theorems.hex_9a.hex_de.Thm_GlobalTheory_FinGL_Mir_card_mul_finrank_eig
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
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G V F : Type} [Group G] [AddCommGroup V] [Module ℂ V] [Field F]
namespace GlobalTheory.FinGL.Mir
theorem _root_.solution [FiniteDimensional ℂ V] [Finite G] [Fintype F] (τ : Representation ℂ G V) {ψ : AddChar F ℂ}
    (hψ : ψ ≠ 1) (K C : Subgroup G) (f l : G → F) (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x + f y)
    (hl : ∀ x ∈ K, ∀ y ∈ K, l (x * y) = l x + l y) (hs : ∀ t, ∃ x ∈ K, l x = t) (hC : ∀ x, x ∈ C ↔ x ∈ K ∧ l x = 0) :
    finrank ℂ (eig τ C fun g => ψ (f g)) = ∑ c : F, finrank ℂ (eig τ K fun g => ψ (f g + c * l g)) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype C := Fintype.ofFinite C
  have hK : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let φ : K →* Multiplicative F := MonoidHom.mk' (fun k => Multiplicative.ofAdd (l k)) fun x y => by
    rw [← ofAdd_add, Subgroup.coe_mul, hl _ x.2 _ y.2]
  have hφ : φ.range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro t
    obtain ⟨x, hx, e⟩ := hs t.toAdd
    exact ⟨⟨x, hx⟩, by show Multiplicative.ofAdd (l x) = t; rw [e]; rfl⟩
  let ε : C ≃ {k : K // l k = 0} :=
    { toFun := fun c => ⟨⟨c, ((hC c).1 c.2).1⟩, ((hC c).1 c.2).2⟩
      invFun := fun k => ⟨k.1, (hC _).2 ⟨k.1.2, k.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Fintype.card K = Fintype.card C * Fintype.card F := by
    have h1 := φ.ker.card_mul_index
    rw [Subgroup.index_ker, hφ, Subgroup.card_top, Nat.card_eq_fintype_card (α := K),
      Nat.card_eq_fintype_card (α := Multiplicative F), Fintype.card_multiplicative] at h1
    rw [← h1, ← Nat.card_eq_fintype_card (α := C)]
    congr 1
    exact (Nat.card_congr ε).symm
  have h0 := card_mul_finrank_eig τ ψ C f fun x hx y hy => hf x ((hC x).1 hx).1 y ((hC y).1 hy).1
  have h1 : ∀ c : F, _ := fun c => card_mul_finrank_eig τ ψ K (fun g => f g + c * l g) fun x hx y hy => by
    simp only [hf x hx y hy, hl x hx y hy]; ring
  have h2 : (Fintype.card K : ℂ) * finrank ℂ (eig τ C fun g => ψ (f g)) =
      (Fintype.card K : ℂ) * ∑ c : F, (finrank ℂ (eig τ K fun g => ψ (f g + c * l g)) : ℂ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm, hcard, Nat.cast_mul, mul_right_comm, h0]
    have h3 : ∀ k : K, ∑ c : F, ψ (-(f k + c * l k)) * LinearMap.trace ℂ V (τ k) =
        if l k = 0 then ψ (-f k) * LinearMap.trace ℂ V (τ k) * Fintype.card F else 0 := by
      intro k
      have h4 := AddChar.sum_mulShift (-l k) (AddChar.IsPrimitive.of_ne_one hψ)
      have h5 : ∀ c : F, ψ (-(f k + c * l k)) * LinearMap.trace ℂ V (τ k) =
          ψ (-f k) * LinearMap.trace ℂ V (τ k) * ψ (c * -l k) := by
        intro c
        rw [mul_right_comm, ← AddChar.map_add_eq_mul]
        congr 2
        ring
      rw [Finset.sum_congr rfl fun c _ => h5 c, ← Finset.mul_sum, h4]
      by_cases h : l k = 0 <;> simp [h]
    rw [Finset.sum_congr rfl fun k _ => h3 k, ← Finset.sum_filter,
      Finset.sum_subtype (p := fun k : K => l k = 0) _ (by simp), Finset.sum_mul]
    exact Fintype.sum_equiv ε _ _ fun c => rfl
  exact_mod_cast mul_left_cancel₀ hK h2
end GlobalTheory.FinGL.Mir
