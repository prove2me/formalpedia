-- Prove2me | Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:22:46.153165+00:00
-- url     : https://prove2.me/theorems/87031bbf-4440-53a4-9c13-3e8478a4c275
-- title:
--   PZBasis
-- statement:
--   Definitions and structural lemmas for PZBasis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PZBasis.lean

import Mathlib
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
import Definitions.hex_ff.hex_ac.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_KronDetScalar
import Definitions.hex_9d.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_Inhabit
import Definitions.hex_9f.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_GramMatrixDuality
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_97.hex_b0.Thm_Formalism_GradedWeylDivisibility_tensorBasis
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4a.hex_bd.Thm_Formalism_L2_Col_dualWeyl_eq_weyl
import Theorems.hex_a5.hex_0f.Thm_Formalism_L2_Col_map_mem_weyl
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open Module MvPolynomial
open scoped Matrix TensorProduct
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.GradedWeylDivisibility
open Formalism.REAL (fockF)
section LI
theorem li_semilin_gen {K F V M ι κ : Type} [Field K] [Field F] [AddCommGroup V] [Module K V] [AddCommGroup M] [Module F M]
    (σ : K →+* F) (e : V →ₛₗ[σ] M) (b : Basis ι K V) (hb : LinearIndependent F fun i => e (b i))
    (v : κ → V) (hv : LinearIndependent K v) : LinearIndependent F fun a => e (v a) := by
  classical
  have hfun : ∀ a : κ, ∃ f : V →ₗ[K] K, ∀ a', f (v a') = if a' = a then 1 else 0 := by
    intro a
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.lapply a).comp hv.repr)
    refine ⟨g, fun a' => ?_⟩
    have h := LinearMap.congr_fun hg ⟨v a', Submodule.subset_span (Set.mem_range_self a')⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply] at h
    rw [h, hv.repr_eq_single a' _ rfl, Finsupp.single_apply]
  rw [linearIndependent_iff']
  intro s g hg a ha
  obtain ⟨f, hf⟩ := hfun a
  set T : Finset ι := s.biUnion fun a' => (b.repr (v a')).support with hT
  have hx_eq : ∀ x : V, (b.repr x).support ⊆ T → x = ∑ i ∈ T, b.repr x i • b i := by
    intro x hx
    conv_lhs => rw [← b.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hx]
    intro i _
    exact zero_smul K _
  have hsub : ∀ a' ∈ s, (b.repr (v a')).support ⊆ T := fun a' ha' =>
    Finset.subset_biUnion_of_mem (fun a' => (b.repr (v a')).support) ha'
  have hexp : ∀ a' ∈ s, e (v a') = ∑ i ∈ T, σ (b.repr (v a') i) • e (b i) := by
    intro a' ha'
    conv_lhs => rw [hx_eq (v a') (hsub a' ha')]
    rw [map_sum]
    simp only [map_smulₛₗ]
  have hfv : ∀ a' ∈ s, f (v a') = ∑ i ∈ T, b.repr (v a') i * f (b i) := by
    intro a' ha'
    conv_lhs => rw [hx_eq (v a') (hsub a' ha')]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have hcoef : ∀ i ∈ T, ∑ a' ∈ s, g a' * σ (b.repr (v a') i) = 0 := by
    have h2 : ∑ i ∈ T, (∑ a' ∈ s, g a' * σ (b.repr (v a') i)) • e (b i) = 0 := by
      rw [← hg]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' ha' => ?_
      rw [hexp a' ha', Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul]
    exact (linearIndependent_iff'.1 hb) T _ h2
  calc g a = ∑ a' ∈ s, g a' * σ (f (v a')) := by
        rw [Finset.sum_eq_single a]
        · rw [hf a, if_pos rfl, map_one, mul_one]
        · intro a' _ hne
          rw [hf a', if_neg hne, map_zero, mul_zero]
        · intro h
          exact absurd ha h
    _ = ∑ a' ∈ s, g a' * σ (∑ i ∈ T, b.repr (v a') i * f (b i)) :=
        Finset.sum_congr rfl fun a' ha' => by rw [hfv a' ha']
    _ = ∑ i ∈ T, σ (f (b i)) * ∑ a' ∈ s, g a' * σ (b.repr (v a') i) := by
        simp only [map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => ?_
        ring
    _ = 0 := Finset.sum_eq_zero fun i hi => by rw [hcoef i hi, mul_zero]
def mapSL {K F σ : Type} [Field K] [Field F] (j : K →+* F) : MvPolynomial σ K →ₛₗ[j] MvPolynomial σ F where
  toFun := MvPolynomial.map j
  map_add' := map_add _
  map_smul' := fun c p => by rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]
theorem map_int_eq (F : Type) [Field F] [CharZero F] {σ : Type} (p : MvPolynomial σ ℤ) :
    MvPolynomial.map (algebraMap ℚ F) (MvPolynomial.map (Int.castRingHom ℚ) p) = MvPolynomial.map (Int.castRingHom F) p := by
  rw [MvPolynomial.map_map, RingHom.ext_int ((algebraMap ℚ F).comp (Int.castRingHom ℚ)) (Int.castRingHom F)]
theorem li_int (F : Type) [Field F] [CharZero F] {N r : ℕ} {M : Submodule ℤ (MvPolynomial (Fin N × Fin N) ℤ)}
    (e : Basis (Fin r) ℤ M) :
    LinearIndependent F fun i => MvPolynomial.map (Int.castRingHom F) (e i : MvPolynomial (Fin N × Fin N) ℤ) := by
  classical
  set v : Fin r → MvPolynomial (Fin N × Fin N) ℚ :=
    fun i => MvPolynomial.map (Int.castRingHom ℚ) (e i : MvPolynomial (Fin N × Fin N) ℤ) with hvdef
  have hvZ : LinearIndependent ℤ v := by
    have h0 : LinearIndependent ℤ fun i => (e i : MvPolynomial (Fin N × Fin N) ℤ) :=
      e.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact h0.map' (MvPolynomial.map (Int.castRingHom ℚ)).toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.2 (MvPolynomial.map_injective _ Int.cast_injective))
  have hvQ : LinearIndependent ℚ v := by
    first
      | exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 hvZ
      | exact (LinearIndependent.iff_fractionRing (R := ℤ) (K := ℚ)).1 hvZ
      | exact hvZ.localization ℚ (nonZeroDivisors ℤ)
  have hb : LinearIndependent F fun m =>
      mapSL (σ := Fin N × Fin N) (algebraMap ℚ F) (MvPolynomial.basisMonomials (Fin N × Fin N) ℚ m) := by
    have h := (MvPolynomial.basisMonomials (Fin N × Fin N) F).linearIndependent
    convert h using 1
    all_goals first
      | rfl
      | (funext m; simp [mapSL, MvPolynomial.coe_basisMonomials])
  have h := li_semilin_gen (algebraMap ℚ F) (mapSL (σ := Fin N × Fin N) (algebraMap ℚ F)) _ hb v hvQ
  convert h using 1
  all_goals first
    | rfl
    | (funext i; exact (map_int_eq F _).symm)
end LI
section One
variable (F : Type) [Field F] [CharZero F] {N r : ℕ} {ν : Fin N → ℕ}
theorem span_int (hν : Antitone ν) (e : Basis (Fin r) ℤ (weyl ℤ N N le_rfl ν)) :
    Submodule.span F (Set.range fun i => MvPolynomial.map (Int.castRingHom F) (e i : MvPolynomial (Fin N × Fin N) ℤ)) =
      dualWeyl F N N ν := by
  rw [dualWeyl_eq_weyl F le_rfl ν hν]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact map_mem_weyl le_rfl ν _ (e i).2
  · unfold weyl
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hx : applyWord ℤ w (hw ℤ le_rfl ν) ∈ weyl ℤ N N le_rfl ν := Submodule.subset_span ⟨w, rfl⟩
    have h := congrArg (fun y : weyl ℤ N N le_rfl ν => MvPolynomial.map (Int.castRingHom F) (y : MvPolynomial (Fin N × Fin N) ℤ))
      (e.sum_repr (⟨applyWord ℤ w (hw ℤ le_rfl ν), hx⟩ : weyl ℤ N N le_rfl ν))
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum] at h
    rw [SetLike.mem_coe]
    show applyWord F w (hw F le_rfl ν) ∈ _
    rw [← lclosedeq_hw_map (Int.castRingHom F), lclosedeq_applyWord_map, ← h]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_zsmul]
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
end One
section Prod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (lam : ι → DomWeight n) {r : ι → ℕ}
  (e : ∀ τ, Basis (Fin (r τ)) ℤ (weyl ℤ n n le_rfl (lam τ).natW))
def prodZ (I : ∀ τ, Fin (r τ)) : MvPolynomial (ι × Fin n × Fin n) ℤ :=
  Formalism.MainNotions.flipTwoThree.ten fun τ => (e τ (I τ) : MvPolynomial (Fin n × Fin n) ℤ)
theorem map_prodZ (F : Type) [Field F] (I : ∀ τ, Fin (r τ)) :
    MvPolynomial.map (Int.castRingHom F) (prodZ lam e I) =
      ∏ s, blockEmb F s (MvPolynomial.map (Int.castRingHom F) (e s (I s) : MvPolynomial (Fin n × Fin n) ℤ)) := by
  unfold prodZ Formalism.MainNotions.flipTwoThree.ten blockEmb
  rw [map_prod]
  exact Finset.prod_congr rfl fun τ _ => MvPolynomial.map_rename _ _ _
theorem prodZ_span : Submodule.span ℤ (Set.range (prodZ lam e)) = Submodule.span ℤ
    {p | ∃ f : ι → MvPolynomial (Fin n × Fin n) ℤ, (∀ τ, f τ ∈ delSq ℤ n (lam τ)) ∧ p = Formalism.MainNotions.flipTwoThree.ten f} := by
  apply le_antisymm
  · refine Submodule.span_mono ?_
    rintro _ ⟨I, rfl⟩
    exact ⟨fun τ => e τ (I τ), fun τ => (e τ (I τ)).2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have hfτ : ∀ τ, f τ = ∑ i, (e τ).repr ⟨f τ, hf τ⟩ i • (e τ i : MvPolynomial (Fin n × Fin n) ℤ) := by
      intro τ
      have := congrArg Subtype.val ((e τ).sum_repr ⟨f τ, hf τ⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    rw [SetLike.mem_coe]
    unfold Formalism.MainNotions.flipTwoThree.ten
    rw [Finset.prod_congr rfl (fun τ _ => by rw [hfτ τ, map_sum]), Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Submodule.sum_mem _ fun I _ => ?_
    have : (∏ τ, rename (Prod.mk τ) ((e τ).repr ⟨f τ, hf τ⟩ (I τ) • (e τ (I τ) : MvPolynomial (Fin n × Fin n) ℤ))) =
        (∏ τ, (e τ).repr ⟨f τ, hf τ⟩ (I τ)) • prodZ lam e I := by
      unfold prodZ Formalism.MainNotions.flipTwoThree.ten
      rw [← Finset.prod_smul]
      exact Finset.prod_congr rfl fun τ _ => map_zsmul _ _ _
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)
def zOf : ZBasis lam where
  J0 := ∀ τ, Fin (r τ)
  bZ := prodZ lam e
  span_eq := prodZ_span lam e
  li := fun F _ _ => by
    have h := (tensorBasis F F ι n n (fun τ => Fin (r τ)) (fun τ => nablaSq F n (lam τ))
      (fun τ i => MvPolynomial.map (Int.castRingHom F) (e τ i : MvPolynomial (Fin n × Fin n) ℤ))
      (fun τ => li_int F (e τ)) (fun τ => span_int F (natW_anti (lam τ)) (e τ))).1
    simpa only [map_prodZ] using h
  span_F := fun F _ _ => by
    have h := (tensorBasis F F ι n n (fun τ => Fin (r τ)) (fun τ => nablaSq F n (lam τ))
      (fun τ i => MvPolynomial.map (Int.castRingHom F) (e τ i : MvPolynomial (Fin n × Fin n) ℤ))
      (fun τ => li_int F (e τ)) (fun τ => span_int F (natW_anti (lam τ)) (e τ))).2
    simp only [map_prodZ]
    exact h
end Prod
section Gram
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (lam : ι → DomWeight n) {r : ι → ℕ}
  (e : ∀ τ, Basis (Fin (r τ)) ℤ (weyl ℤ n n le_rfl (lam τ).natW))
end Gram
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


