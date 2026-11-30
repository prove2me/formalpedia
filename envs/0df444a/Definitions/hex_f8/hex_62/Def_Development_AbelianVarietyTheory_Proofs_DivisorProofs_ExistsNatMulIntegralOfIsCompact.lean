-- Prove2me | Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:00:22.785695+00:00
-- url     : https://prove2.me/theorems/f8626d9e-4ef8-5df7-a9c8-8ed96114fdce
-- title:
--   Exists Nat Mul Integral Of Is Compact
-- statement:
--   Definitions and structural lemmas for Exists Nat Mul Integral Of Is Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIntegralOfIsCompact.lean

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_94.hex_5f.Thm_GlobalTheory_IntegralFinAdele_exists_nat_mul_integral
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain
open scoped Classical
namespace GlobalTheory.WeilM
variable (F : Type) [Field F] [NumberField F]
open NumberField IsDedekindDomain in
open scoped Classical in
variable (F : Type) [Field F] [NumberField F] in
lemma natCast_mul_mem_adicCompletionIntegers (N : ℕ) {b : FiniteAdeleRing (𝓞 F) F}
    {v : HeightOneSpectrum (𝓞 F)} (hb : b v ∈ HeightOneSpectrum.adicCompletionIntegers F v) :
    ((N : FiniteAdeleRing (𝓞 F) F) * b) v ∈ HeightOneSpectrum.adicCompletionIntegers F v := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hb N
open NumberField IsDedekindDomain in
open scoped Classical in
variable (F : Type) [Field F] [NumberField F] in

theorem _root_.GlobalTheory.WeilM.exists_nat_mul_integral_of_isCompact {κ : Type} [Fintype κ]
    {K : Set (κ → FiniteAdeleRing (𝓞 F) F)}
    (hK : IsCompact K) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ K, ∀ i v,
      ((N : FiniteAdeleRing (𝓞 F) F) * x i) v ∈ HeightOneSpectrum.adicCompletionIntegers F v := by
  have hW : IsOpen {a : FiniteAdeleRing (𝓞 F) F |
      ∀ v, a v ∈ HeightOneSpectrum.adicCompletionIntegers F v} :=
    RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring _
  have hopen : ∀ m : ℕ, IsOpen {x : κ → FiniteAdeleRing (𝓞 F) F | ∀ i v,
      (((m + 1 : ℕ) : FiniteAdeleRing (𝓞 F) F) * x i) v ∈
        HeightOneSpectrum.adicCompletionIntegers F v} := by
    intro m
    have hopen' : IsOpen (⋂ i : κ, (fun x : κ → FiniteAdeleRing (𝓞 F) F =>
        ((m + 1 : ℕ) : FiniteAdeleRing (𝓞 F) F) * x i) ⁻¹'
          {a : FiniteAdeleRing (𝓞 F) F | ∀ v, a v ∈ HeightOneSpectrum.adicCompletionIntegers F v}) :=
      isOpen_iInter_of_finite fun i => hW.preimage (continuous_const.mul (continuous_apply i))
    simpa only [Set.preimage_setOf_eq, Set.iInter_setOf] using hopen'
  have hcover : K ⊆ ⋃ m : ℕ, {x : κ → FiniteAdeleRing (𝓞 F) F | ∀ i v,
      (((m + 1 : ℕ) : FiniteAdeleRing (𝓞 F) F) * x i) v ∈
        HeightOneSpectrum.adicCompletionIntegers F v} := by
    intro x _
    choose M hM hMx using fun i => _root_.GlobalTheory.IntegralFinAdele.exists_nat_mul_integral F (x i)
    refine Set.mem_iUnion.mpr ⟨(∏ i, M i) - 1, fun i v => ?_⟩
    have hpos : 0 < ∏ i, M i := Finset.prod_pos fun i _ => hM i
    rw [Nat.sub_add_cancel hpos]
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem M (Finset.mem_univ i)
    rw [he, Nat.cast_mul, mul_comm ((M i : ℕ) : FiniteAdeleRing (𝓞 F) F), mul_assoc]
    exact natCast_mul_mem_adicCompletionIntegers F e (hMx i v)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ hopen hcover
  · refine ⟨∏ m ∈ t, (m + 1), Finset.prod_pos fun m _ => m.succ_pos, fun x hx i v => ?_⟩
    obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.mp (ht hx)
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun m : ℕ => m + 1) hm
    rw [he, Nat.cast_mul, mul_comm ((((m + 1 : ℕ)) : FiniteAdeleRing (𝓞 F) F)), mul_assoc]
    exact natCast_mul_mem_adicCompletionIntegers F e (hxm i v)
def denomLattice (κ : Type) (N : ℕ) : Submodule ℤ (κ → mixedEmbedding.mixedSpace F) where
  carrier := {x | ∀ i, (N : ℝ) • x i ∈ mixedEmbedding.integerLattice F}
  zero_mem' := fun i => by simp
  add_mem' := fun ha hb i => by
    rw [Pi.add_apply, smul_add]; exact add_mem (ha i) (hb i)
  smul_mem' := fun c x hx i => by
    rw [Pi.smul_apply, smul_comm]; exact Submodule.smul_mem _ c (hx i)
open NumberField IsDedekindDomain in
open scoped Classical in
variable (F : Type) [Field F] [NumberField F] in
theorem _root_.GlobalTheory.WeilM.discreteTopology_denomLattice (κ : Type) [Fintype κ] {N : ℕ} (hN : 0 < N) :
    DiscreteTopology (_root_.GlobalTheory.WeilM.denomLattice F κ N) := by
  let ψ : _root_.GlobalTheory.WeilM.denomLattice F κ N → (κ → mixedEmbedding.integerLattice F) :=
    fun z i => ⟨(N : ℝ) • (z : κ → mixedEmbedding.mixedSpace F) i, z.2 i⟩
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine DiscreteTopology.of_continuous_injective (f := ψ) ?_ ?_
  · refine continuous_pi fun i => ?_
    show Continuous fun z : _root_.GlobalTheory.WeilM.denomLattice F κ N =>
      (⟨(N : ℝ) • (z : κ → mixedEmbedding.mixedSpace F) i, z.2 i⟩ : mixedEmbedding.integerLattice F)
    exact Continuous.subtype_mk ((continuous_const (y := (N : ℝ))).smul
      ((continuous_apply (A := fun _ : κ => mixedEmbedding.mixedSpace F) i).comp
        continuous_subtype_val)) _
  · intro z w hzw
    refine Subtype.ext (funext fun i => smul_right_injective _ hN' ?_)
    exact congrArg (fun p => ((p i : mixedEmbedding.integerLattice F) :
      mixedEmbedding.mixedSpace F)) hzw
open NumberField IsDedekindDomain in
open scoped Classical in
variable (F : Type) [Field F] [NumberField F] in
theorem _root_.GlobalTheory.WeilM.pureA_algebraMap {κ : Type} (f : (κ → mixedEmbedding.mixedSpace F) → ℂ)
    (g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (ξ : κ → F) :
    _root_.GlobalTheory.WeilM.pureA F f g (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i)) =
      f (fun i => mixedEmbedding F (ξ i)) *
        g (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ i)) := by
  unfold _root_.GlobalTheory.WeilM.pureA
  congr 2
  funext i
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  ext w
  · simp [mixedEmbedding.mixedEmbedding_apply_isReal]
  · simp [mixedEmbedding.mixedEmbedding_apply_isComplex]
open NumberField IsDedekindDomain in
open scoped Classical in
variable (F : Type) [Field F] [NumberField F] in
lemma summable_norm_schwartz_on_discrete_lattice {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (f : SchwartzMap E ℂ) : Summable fun z : L => ‖f z‖ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = Module.finrank ℤ L + 1 := ⟨_, rfl⟩
  have hr : -(k : ℝ) < -(Module.finrank ℤ L : ℝ) := by
    rw [hk]; push_cast; linarith
  refine Summable.of_norm_bounded_eventually
    ((ZLattice.summable_norm_rpow L (-(k : ℝ)) hr).mul_left (SchwartzMap.seminorm ℝ k 0 f)) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with z hz
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hle := SchwartzMap.le_seminorm ℝ k 0 f (z : E)
  rw [norm_iteratedFDeriv_zero] at hle
  rw [norm_norm, Real.rpow_neg hz'.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hz' k), mul_comm]
  exact hle
open NumberField IsDedekindDomain in
open scoped Classical in
variable (F : Type) [Field F] [NumberField F] in
lemma mem_integers_of_forall_integral_finiteAdele (x : F)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), (algebraMap F (FiniteAdeleRing (𝓞 F) F) x) v ∈
      HeightOneSpectrum.adicCompletionIntegers F v) : x ∈ (algebraMap (𝓞 F) F).range := by
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one F x fun v => ?_
  have hv := h v
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hv
  simpa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation] using hv
open NumberField IsDedekindDomain in
open scoped Classical in
variable (F : Type) [Field F] [NumberField F] in

theorem _root_.GlobalTheory.WeilM.summable_pureA {κ : Type} [Fintype κ]
    (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ)
    {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ}
    (hg : g ∈ _root_.GlobalTheory.WeilM.SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    Summable fun ξ : κ → F =>
      _root_.GlobalTheory.WeilM.pureA F f g (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i)) := by
  have hg' : IsLocallyConstant g ∧ HasCompactSupport g := hg
  obtain ⟨hloc, hcpt⟩ := hg'
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuous hloc.continuous
  obtain ⟨N, hN, hNK⟩ := _root_.GlobalTheory.WeilM.exists_nat_mul_integral_of_isCompact F (K := tsupport g) hcpt
  haveI := _root_.GlobalTheory.WeilM.discreteTopology_denomLattice F κ hN
  have hL : Summable (((_root_.GlobalTheory.WeilM.denomLattice F κ N : Submodule ℤ _) :
      Set (κ → mixedEmbedding.mixedSpace F)).indicator fun z => ‖f z‖) :=
    summable_subtype_iff_indicator.mp
      (summable_norm_schwartz_on_discrete_lattice (_root_.GlobalTheory.WeilM.denomLattice F κ N) f)
  have hinj : Function.Injective fun ξ : κ → F => fun i => mixedEmbedding F (ξ i) :=
    fun ξ η h => funext fun i => mixedEmbedding_injective F (congrFun h i)
  refine Summable.of_norm_bounded_eventually ((hL.comp_injective hinj).mul_left B)
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [_root_.GlobalTheory.WeilM.pureA_algebraMap, norm_mul, Function.comp_apply]
  by_cases hξ : g (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ i)) = 0
  · rw [hξ, norm_zero, mul_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hB 0))
      (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
  · have hmem : (fun i => mixedEmbedding F (ξ i)) ∈ _root_.GlobalTheory.WeilM.denomLattice F κ N := by
      show ∀ i, (N : ℝ) • mixedEmbedding F (ξ i) ∈ mixedEmbedding.integerLattice F
      intro i
      have hint : ∀ v, (algebraMap F (FiniteAdeleRing (𝓞 F) F) (N * ξ i)) v ∈
          HeightOneSpectrum.adicCompletionIntegers F v := by
        intro v
        have h := hNK _ (subset_tsupport g hξ) i v
        rwa [show (N : FiniteAdeleRing (𝓞 F) F) * algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ i) =
          algebraMap F (FiniteAdeleRing (𝓞 F) F) (N * ξ i) by simp] at h
      obtain ⟨y, hy⟩ := mem_integers_of_forall_integral_finiteAdele F _ hint
      rw [Nat.cast_smul_eq_nsmul ℝ, ← map_nsmul, nsmul_eq_mul, ← hy]
      exact ⟨y, rfl⟩
    rw [Set.indicator_of_mem hmem, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
open NumberField IsDedekindDomain in
open scoped Classical in
variable (F : Type) [Field F] [NumberField F] in

theorem _root_.GlobalTheory.WeilM.summable_of_mem_schA {κ : Type} [Fintype κ]
    {Φ : (κ → AdeleRing (𝓞 F) F) → ℂ} (hΦ : Φ ∈ _root_.GlobalTheory.WeilM.schA F κ) :
    Summable fun ξ : κ → F => Φ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i)) := by
  unfold _root_.GlobalTheory.WeilM.schA at hΦ
  induction hΦ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, g, hg, rfl⟩ := hx
    exact _root_.GlobalTheory.WeilM.summable_pureA F f hg
  | zero => simpa using (summable_zero : Summable fun _ : κ → F => (0 : ℂ))
  | add x y _ _ hx hy => simpa only [Pi.add_apply] using hx.add hy
  | smul a x _ hx => simpa only [Pi.smul_apply, smul_eq_mul] using hx.mul_left a
open NumberField IsDedekindDomain in
open scoped Classical in
variable (F : Type) [Field F] [NumberField F] in
theorem _root_.GlobalTheory.WeilM.thetaSum_add {κ : Type} [Fintype κ]
    {Φ Ψ : (κ → AdeleRing (𝓞 F) F) → ℂ} (hΦ : Φ ∈ _root_.GlobalTheory.WeilM.schA F κ)
    (hΨ : Ψ ∈ _root_.GlobalTheory.WeilM.schA F κ) :
    _root_.GlobalTheory.WeilM.thetaSum F (Φ + Ψ) =
      _root_.GlobalTheory.WeilM.thetaSum F Φ + _root_.GlobalTheory.WeilM.thetaSum F Ψ := by
  unfold _root_.GlobalTheory.WeilM.thetaSum
  simp only [Pi.add_apply]
  exact (_root_.GlobalTheory.WeilM.summable_of_mem_schA F hΦ).tsum_add
    (_root_.GlobalTheory.WeilM.summable_of_mem_schA F hΨ)
open NumberField IsDedekindDomain in
open scoped Classical in
variable (F : Type) [Field F] [NumberField F] in
theorem _root_.GlobalTheory.WeilM.thetaSum_smul {κ : Type} (c : ℂ) (Φ : (κ → AdeleRing (𝓞 F) F) → ℂ) :
    _root_.GlobalTheory.WeilM.thetaSum F (c • Φ) = c * _root_.GlobalTheory.WeilM.thetaSum F Φ := by
  unfold _root_.GlobalTheory.WeilM.thetaSum
  simp only [Pi.smul_apply, smul_eq_mul]
  exact tsum_mul_left
def thetaLin (κ : Type) [Fintype κ] : schA F κ →ₗ[ℂ] ℂ where
  toFun Φ := thetaSum F Φ.1
  map_add' Φ Ψ := thetaSum_add F Φ.2 Ψ.2
  map_smul' c Φ := thetaSum_smul F c Φ.1
end GlobalTheory.WeilM


