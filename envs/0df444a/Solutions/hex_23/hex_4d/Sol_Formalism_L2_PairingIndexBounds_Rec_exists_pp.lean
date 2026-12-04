-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.exists_pp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:46:29.614823+00:00
-- url     : https://prove2.me/submissions/72f63383-dc2e-4cce-a962-a73dbd9b266f

import Definitions.hex_8e.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_Statement
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Theorems.hex_45.hex_12.Thm_Formalism_L2_PairingIndexBounds_Rec_mem_lamOf_iff
import Theorems.hex_0b.hex_38.Thm_Formalism_L2_PairingIndexBounds_Rec_exists_sqrt
import Theorems.hex_8e.hex_2e.Thm_Formalism_L2_PairingIndexBounds_Rec_exists_basis
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable (D : D7)
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (cc : Ideal (𝓞 D.host.K)) (hcc : cc ≠ ⊥) :
    ∃ L : PeriodPair, ∀ w : ℂ, w ∈ lamOf D cc 1 ↔ w ∈ L.lattice := by
  obtain ⟨e⟩ := exists_basis D cc hcc
  set ω₁ := psi D (e 0 : 𝓞 D.host.K)
  set ω₂ := psi D (e 1 : 𝓞 D.host.K)

  have hcomb : ∀ c ∈ cc, ∃ m n : ℤ, (m : ℂ) * ω₁ + (n : ℂ) * ω₂ = psi D c := by
    intro c hc
    have hx := e.sum_repr ⟨c, hc⟩
    refine ⟨e.repr ⟨c, hc⟩ 0, e.repr ⟨c, hc⟩ 1, ?_⟩
    rw [Fin.sum_univ_two] at hx
    have hx' := congrArg (fun y : cc => psi D (y : 𝓞 D.host.K)) hx
    simp only [Submodule.coe_add, map_add] at hx'
    rw [← hx']
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_zsmul, map_zsmul, zsmul_eq_mul,
      zsmul_eq_mul]
  have hback : ∀ m n : ℤ, ∃ c ∈ cc, psi D c = (m : ℂ) * ω₁ + (n : ℂ) * ω₂ := by
    intro m n
    refine ⟨m • (e 0 : 𝓞 D.host.K) + n • (e 1 : 𝓞 D.host.K),
      cc.add_mem (Submodule.smul_of_tower_mem _ m (e 0).2) (Submodule.smul_of_tower_mem _ n (e 1).2), ?_⟩
    rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]

  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcc
  obtain ⟨β, hβ⟩ := exists_sqrt D
  have hψc : psi D c ≠ 0 := by
    intro h
    apply hc0
    have h' : D.host.φ₀ (((c : D.host.K) : D.host.E)) = 0 := h
    rw [map_eq_zero_iff _ D.host.φ₀.injective] at h'
    have : ((c : D.host.K) : D.host.E) = 0 := h'
    exact_mod_cast this
  have hψcβ : psi D (c * β) = psi D c * (Complex.I * (Real.sqrt D.host.d : ℂ)) := by
    show D.host.φ₀ _ = D.host.φ₀ _ * _
    rw [← hβ, ← map_mul]
    congr 1
  have hd : (0 : ℝ) < Real.sqrt D.host.d :=
    Real.sqrt_pos.mpr (by exact_mod_cast D.host.hyp.2.1.pos)
  have hmemR : ∀ x ∈ cc, psi D x ∈ Submodule.span ℝ (Set.range ![ω₁, ω₂]) := by
    intro x hx
    obtain ⟨m, n, hmn⟩ := hcomb x hx
    rw [← hmn]
    refine Submodule.add_mem _ ?_ ?_
    · have := Submodule.smul_mem (Submodule.span ℝ (Set.range ![ω₁, ω₂])) (m : ℝ)
        (Submodule.subset_span (⟨0, rfl⟩ : ω₁ ∈ Set.range ![ω₁, ω₂]))
      simpa [Complex.real_smul] using this
    · have := Submodule.smul_mem (Submodule.span ℝ (Set.range ![ω₁, ω₂])) (n : ℝ)
        (Submodule.subset_span (⟨1, rfl⟩ : ω₂ ∈ Set.range ![ω₁, ω₂]))
      simpa [Complex.real_smul] using this
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![ω₁, ω₂]) := by
    intro z _
    have h1 := hmemR c hc
    have h2 := hmemR (c * β) (cc.mul_mem_right β hc)
    have hz : z = (z / psi D c).re • psi D c + ((z / psi D c).im / Real.sqrt D.host.d) • psi D (c * β) := by
      rw [hψcβ, Complex.real_smul, Complex.real_smul]
      have hsd : (Real.sqrt D.host.d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have key : z = psi D c * (((z / psi D c).re : ℂ) + ((z / psi D c).im : ℂ) * Complex.I) := by
        rw [Complex.re_add_im, mul_div_cancel₀ _ hψc]
      conv_lhs => rw [key]
      push_cast
      field_simp
    rw [hz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  have hind : LinearIndependent ℝ ![ω₁, ω₂] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp [Complex.finrank_real_complex])
  refine ⟨⟨ω₁, ω₂, hind⟩, fun w => ?_⟩
  rw [mem_lamOf_iff, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact hcomb c hc
  · rintro ⟨m, n, rfl⟩
    exact hback m n
end Formalism.L2.PairingIndexBounds.Rec
