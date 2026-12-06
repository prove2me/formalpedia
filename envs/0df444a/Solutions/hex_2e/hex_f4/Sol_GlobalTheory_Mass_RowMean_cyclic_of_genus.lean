-- Prove2me | solution 1 for GlobalTheory.Mass.RowMean.cyclic_of_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:48:08.074131+00:00
-- url     : https://prove2.me/submissions/e7534a0e-32c9-4c1a-8e31-00b0e1b4aa12

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_f9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassEqWeightedSumFibres
import Definitions.hex_3f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumTransportEquivariant
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryStabilizerSubspaceProd
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmDataMaximalRealSubfield
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbSumFibreEquiv
import Theorems.hex_47.hex_d4.Thm_GlobalTheory_Mass_RowMean_gmap_loc_dual
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2f.hex_c7.Thm_Formalism_HermitianLatticesTheory_genusBasic_hS
import Theorems.hex_b1.hex_c2.Thm_Formalism_HermitianLatticesTheory_genusBasic_lg
import Theorems.hex_f9.hex_55.Thm_Formalism_HermitianLatticesTheory_locBasic_le_locS
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedHermitianSpace_IsBalancedSpace_eq
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_88.hex_b2.Thm_GlobalTheory_Mass_OrbTransport_main
import Theorems.hex_59.hex_c1.Thm_GlobalTheory_Mass_SplitOver_cyc_iff
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_66.hex_1c.Thm_GlobalTheory_Mass_SplitOver_smul_mem_of_gen
import Theorems.hex_98.hex_4a.Thm_GlobalTheory_Mass_StabSplit_main
import Theorems.hex_c8.hex_17.Thm_GlobalTheory_Mass_StabSplit_res_apply
import Theorems.hex_f2.hex_d1.Thm_GlobalTheory_Mass_Transp_main
import Theorems.hex_c7.hex_a6.Thm_GlobalTheory_NormOneSplit_exists_forall_hom_eq
import Theorems.hex_41.hex_0b.Thm_GlobalTheory_NormOneSplit_finite_hom
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_NormOneSplit_ker_isMaximal
import Theorems.hex_11.hex_1c.Thm_GlobalTheory_NormOneSplit_mem_span_iff
import Theorems.hex_62.hex_cc.Thm_GlobalTheory_SublatticeFacts_main
import Theorems.hex_f0.hex_c7.Thm_GlobalTheory_VectorInclusion_main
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
attribute [local simp] GlobalTheory.Mass.StabSplit.res_apply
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
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowMean
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.SplitOver GlobalTheory.NormOneSplit
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.Mass.RowMean
theorem _root_.solution (h : V →ₗ⋆[K] V →ₗ[K] K) (hK : IsCMUnram K) (hs : h.IsSymm) (hn : h.Nondegenerate)
    {T : ℕ} (hT : T.Prime)
    (hsp : ∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2)
    (L : Submodule (𝓞 K) V) (hL : IsIntLat h L)
    (e : Nonempty ((↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})))
    (M : Submodule (𝓞 K) V) (hM : M ∈ genus h L) :
    IsIntLat h M ∧ ∃ x ∈ dual h M, (∀ y ∈ dual h M, ∃ r : 𝓞 K, y - r • x ∈ M) ∧
      ∀ r : 𝓞 K, r • x ∈ M ↔ r ∈ Ideal.span {(T : 𝓞 K)} := by
  classical
  haveI := Fact.mk hT
  haveI := finite_hom (E := K) hT
  letI := Fintype.ofFinite (𝓞 K →+* ZMod T)
  obtain ⟨hMi, hd⟩ := (DiscOrder.main K V h hK hs hn L hL).2.2.2.1 M hM
  refine ⟨hMi, ?_⟩
  obtain ⟨x₀, hx₀, g1, g2⟩ := (cyc_iff _ _ _).1 e
  have sm : ∀ (g : V ≃ₗ[K] V) (r : 𝓞 K) (v : V), g (r • v) = r • g v := fun g r v =>
    (g.toLinearMap.restrictScalars (𝓞 K)).map_smul r v
  have kill : ∀ r ∈ Ideal.span {(T : 𝓞 K)}, ∀ y ∈ dual h M, r • y ∈ M := by
    intro r hr y hy
    refine genusBasic_lg (K := K) M _ fun P hP => ?_
    obtain ⟨g, hg, hgL⟩ := hM.2 P hP
    have h1 : y ∈ loc (K := K) P (dual h M) := locBasic_le_locS _ _ hy
    rw [← gmap_loc_dual h hs L M hL.1 hM.1 P hP.isPrime g hg hgL] at h1
    obtain ⟨w, ⟨s, hs', hw⟩, rfl⟩ := h1
    rw [← hgL]
    refine ⟨r • w, ⟨s, hs', ?_⟩, sm g r w⟩
    rw [smul_comm]
    exact smul_mem_of_gen g1 g2 hr hw
  have ex : ∀ ψ : 𝓞 K →+* ZMod T, ∃ x ∈ dual h M, ∀ r : 𝓞 K, r • x ∈ M → ψ r = 0 := by
    intro ψ
    have hP := ker_isMaximal ψ
    obtain ⟨g, hg, hgL⟩ := hM.2 _ hP
    have h1 : g x₀ ∈ gmap g (loc (K := K) (RingHom.ker ψ) (dual h L)) :=
      ⟨x₀, locBasic_le_locS _ _ hx₀, rfl⟩
    rw [gmap_loc_dual h hs L M hL.1 hM.1 _ hP.isPrime g hg hgL] at h1
    obtain ⟨s, hs', hw⟩ := h1
    refine ⟨_, hw, fun r hr => ?_⟩
    have h2 : r • s • g x₀ ∈ loc (K := K) (RingHom.ker ψ) M := locBasic_le_locS _ _ hr
    rw [← hgL] at h2
    obtain ⟨w, ⟨t, ht, hw'⟩, e2⟩ := h2
    have e3 : w = r • s • x₀ := g.injective (by rw [sm, sm]; exact e2)
    rw [e3, ← mul_smul, ← mul_smul, g2, mem_span_iff hT hsp] at hw'
    have h4 := hw' ψ
    rw [map_mul, map_mul] at h4
    have s0 : ψ s ≠ 0 := genusBasic_hS (K := K) _ hP s hs'
    have t0 : ψ t ≠ 0 := genusBasic_hS (K := K) _ hP t ht
    simpa [s0, t0] using h4
  choose xs hxs hann using ex
  choose es hes using fun ψ : 𝓞 K →+* ZMod T =>
    exists_forall_hom_eq (R := 𝓞 K) (T := T) (fun χ => if χ = ψ then 1 else 0)
  have hx : ∑ ψ, es ψ • xs ψ ∈ dual h M :=
    Submodule.sum_mem _ fun ψ _ => Submodule.smul_mem _ _ (hxs ψ)
  have ann : ∀ r : 𝓞 K, r • ∑ ψ, es ψ • xs ψ ∈ M ↔ r ∈ Ideal.span {(T : 𝓞 K)} := by
    refine fun r => ⟨fun hr => (mem_span_iff hT hsp r).2 fun ψ => ?_, fun hr => kill r hr _ hx⟩
    have h1 := M.smul_mem (es ψ) hr
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ψ), smul_add, smul_add] at h1
    have h2 : es ψ • r • ∑ χ ∈ Finset.univ.erase ψ, es χ • xs χ ∈ M := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Submodule.sum_mem _ fun χ hχ => ?_
      rw [← mul_smul, ← mul_smul]
      refine kill _ ((mem_span_iff hT hsp _).2 fun ρ => ?_) _ (hxs χ)
      rw [map_mul, map_mul, hes, hes]
      by_cases h3 : ρ = χ
      · rw [if_neg (h3 ▸ Finset.ne_of_mem_erase hχ), zero_mul, zero_mul]
      · rw [if_neg h3, mul_zero]
    have h3 := (Submodule.add_mem_iff_left _ h2).1 h1
    rw [← mul_smul, ← mul_smul] at h3
    have h4 := hann ψ _ h3
    simpa [hes] using h4
  refine ⟨_, hx, ?_, ann⟩
  set x := ∑ ψ, es ψ • xs ψ
  let f : 𝓞 K →ₗ[𝓞 K] (↥(dual h M) ⧸ M.comap (dual h M).subtype) :=
    (M.comap (dual h M).subtype).mkQ ∘ₗ LinearMap.toSpanSingleton (𝓞 K) (dual h M) ⟨x, hx⟩
  have hk : Ideal.span {(T : 𝓞 K)} = LinearMap.ker f := by
    ext r
    rw [← ann, LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero (M.comap (dual h M).subtype)
      (x := r • (⟨x, hx⟩ : dual h M))).symm
  let f' := Submodule.liftQ (Ideal.span {(T : 𝓞 K)}) f hk.le
  have inj : Function.Injective f' :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hk.ge)
  have hc : Nat.card (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)}) =
      Nat.card (↥(dual h M) ⧸ M.comap (dual h M).subtype) := by
    obtain ⟨e⟩ := e
    rw [← Nat.card_congr e.toEquiv]
    exact hd.symm
  haveI : Finite (↥(dual h M) ⧸ M.comap (dual h M).subtype) :=
    Nat.finite_of_card_ne_zero (DiscOrder.main K V h hK hs hn M hMi).1
  have sur := ((Nat.bijective_iff_injective_and_card f').2 ⟨inj, hc⟩).2
  intro y hy
  obtain ⟨a, ha⟩ := sur (Submodule.Quotient.mk ⟨y, hy⟩)
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨r, (Submodule.Quotient.eq (M.comap (dual h M).subtype) (x := ⟨y, hy⟩)
    (y := r • (⟨x, hx⟩ : dual h M))).1 ha.symm⟩
end GlobalTheory.Mass.RowMean
