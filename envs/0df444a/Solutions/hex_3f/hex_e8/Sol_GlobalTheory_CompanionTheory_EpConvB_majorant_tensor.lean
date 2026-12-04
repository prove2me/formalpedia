-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpConvB.majorant_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:15:05.266136+00:00
-- url     : https://prove2.me/submissions/f9adfaad-8870-4f44-b02b-4bce7b2c8d37

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAdeleWeight
import Definitions.hex_05.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtra
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe
import Theorems.hex_5a.hex_47.Thm_GlobalTheory_CompanionTheory_EpConvB_continuous_inv_entry
import Theorems.hex_6c.hex_03.Thm_GlobalTheory_CompanionTheory_EpConvB_inv_mulVec_mulVec
import Theorems.hex_42.hex_3c.Thm_GlobalTheory_CompanionTheory_EpConvB_fin_mulVec
import Theorems.hex_c1.hex_87.Thm_GlobalTheory_CompanionTheory_EpConvB_inf_mulVec
import Theorems.hex_ef.hex_26.Thm_GlobalTheory_CompanionTheory_EpConvB_adeleWeight_nonneg
import Theorems.hex_aa.hex_18.Thm_GlobalTheory_CompanionTheory_EpConvB_adeleWeight_zero
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_b4.hex_67.Thm_GroundTheory_Global_cosetIndicator_apply
import Theorems.hex_c8.hex_35.Thm_GroundTheory_Global_exists_norm_le_inv_one_add_pow
import Theorems.hex_59.hex_b7.Thm_GroundTheory_Global_exists_subset_idealFiniteAdeles
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_fe.hex_1f.Thm_GroundTheory_Global_isCompact_idealFiniteAdeles
import Theorems.hex_e5.hex_47.Thm_GroundTheory_Global_mem_vadd_idealFiniteAdeles
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.EpConvB.adeleWeight_zero
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpConvB
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EpConvB
theorem _root_.solution (φ : 𝓢(ι → mixedSpace K, ℂ)) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (b : ι → 𝔸ᶠ[K]) {C : Set (GL ι 𝔸[K])} (hC : IsCompact C) (A : ℕ) :
    ∃ (M : ℝ) (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ), 0 ≤ M ∧ ∀ m ∈ C, ∀ y : ι → 𝔸[K],
      ‖GJMatrix.schwartzBruhatTensorPi φ (GJMatrix.finiteTensor fun i ↦ cosetIndicator I (b i))
        ((m : Matrix ι ι 𝔸[K]) *ᵥ y)‖ ≤ M * ∏ i, adeleWeight L A (y i) := by
  set B : Set (ι → 𝔸ᶠ[K]) :=
    Set.pi Set.univ fun i ↦ b i +ᵥ (idealFiniteAdeles I : Set 𝔸ᶠ[K])
  have hB : IsCompact B := isCompact_univ_pi fun i ↦ (isCompact_idealFiniteAdeles I).vadd (b i)
  let T : GL ι 𝔸[K] × (ι → 𝔸ᶠ[K]) → ι → 𝔸ᶠ[K] := fun p i ↦
    ∑ j, Adele2.finRingHom (((p.1⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j) * p.2 j
  have hfc : Continuous (Adele2.finRingHom (K := K)) := continuous_snd
  have hic : Continuous (Adele2.infRingHom (K := K)) :=
    (homeomorphMixedSpace K).continuous.comp continuous_fst
  have hT : Continuous T := continuous_pi fun i ↦ continuous_finset_sum _ fun j _ ↦
    (hfc.comp ((continuous_inv_entry i j).comp continuous_fst)).mul
      ((continuous_apply j).comp continuous_snd)
  set S : Set 𝔸ᶠ[K] := ⋃ i : ι, (fun x : ι → 𝔸ᶠ[K] ↦ x i) '' (T '' (C ×ˢ B))
  have hS : IsCompact S := isCompact_iUnion fun i ↦
    ((hC.prod hB).image hT).image (continuous_apply i)
  obtain ⟨L, hL⟩ := exists_subset_idealFiniteAdeles hS
  have hfin : ∀ m ∈ C, ∀ y : ι → 𝔸[K],
      (∀ i, GJMatrix.finPartPi ((m : Matrix ι ι 𝔸[K]) *ᵥ y) i - b i ∈ idealFiniteAdeles I) →
      ∀ i, (y i).2 ∈ idealFiniteAdeles L := by
    intro m hm y hy i
    refine hL (Set.mem_iUnion.2 ⟨i, _, ⟨(m, GJMatrix.finPartPi ((m : Matrix ι ι 𝔸[K]) *ᵥ y)),
      ⟨hm, fun j _ ↦ mem_vadd_idealFiniteAdeles.2 (hy j)⟩, rfl⟩, ?_⟩)
    have h := fin_mulVec ((m⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) ((m : Matrix ι ι 𝔸[K]) *ᵥ y) i
    rw [inv_mulVec_mulVec] at h
    exact h.symm
  let c : GL ι 𝔸[K] → ℝ := fun h ↦ ∑ i, ∑ j,
    ‖Adele2.infRingHom (((h⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j)‖
  have hc : Continuous c := continuous_finset_sum _ fun i _ ↦ continuous_finset_sum _ fun j _ ↦
    (hic.comp (continuous_inv_entry i j)).norm
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn hc.continuousOn
  set D' := max D 1
  have hD1 : 1 ≤ D' := le_max_right _ _
  have hD0 : 0 < D' := zero_lt_one.trans_le hD1
  set N := Fintype.card ι
  obtain ⟨P, hP, hφ⟩ := GroundTheory.Global.exists_norm_le_inv_one_add_pow φ (N * A)
  refine ⟨P * D' ^ (N * A), L, by positivity, fun m hm y ↦ ?_⟩
  have hR0 : 0 ≤ P * D' ^ (N * A) * ∏ i, adeleWeight L A (y i) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ adeleWeight_nonneg _ _ _)
  set Y := (m : Matrix ι ι 𝔸[K]) *ᵥ y
  simp only [GJMatrix.schwartzBruhatTensorPi, GJMatrix.finiteTensor, cosetIndicator_apply,
    Finset.prod_boole, Finset.mem_univ, true_implies]
  by_cases hm' : ∀ i, GJMatrix.finPartPi Y i - b i ∈ idealFiniteAdeles I
  · rw [if_pos hm', mul_one]
    have hy := hfin m hm y hm'
    set z := GJMatrix.infPartPi Y
    have hcD : c m ≤ D' := (le_abs_self _).trans
      (((Real.norm_eq_abs _).symm.trans_le (hD m hm)).trans (le_max_left _ _))
    have hyz : ∀ i, ‖homeomorphMixedSpace K (y i).1‖ ≤ D' * ‖z‖ := by
      intro i
      have h := inf_mulVec ((m⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) Y i
      rw [inv_mulVec_mulVec] at h
      rw [h]
      have h1 : ∀ j, ‖Adele2.infRingHom (((m⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j) *
          homeomorphMixedSpace K (Y j).1‖ ≤
          ‖Adele2.infRingHom (((m⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j)‖ * ‖z‖ := fun j ↦
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (norm_nonneg _))
      have h2 : ∑ j, ‖Adele2.infRingHom (((m⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j)‖ ≤ c m :=
        Finset.single_le_sum (f := fun i ↦ ∑ j,
          ‖Adele2.infRingHom (((m⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j)‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      calc _ ≤ ∑ j, ‖Adele2.infRingHom (((m⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j) *
            homeomorphMixedSpace K (Y j).1‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖Adele2.infRingHom (((m⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j)‖ * ‖z‖ :=
            Finset.sum_le_sum fun j _ ↦ h1 j
        _ = (∑ j, ‖Adele2.infRingHom (((m⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j)‖) * ‖z‖ := by
            rw [Finset.sum_mul]
        _ ≤ D' * ‖z‖ := mul_le_mul_of_nonneg_right (h2.trans hcD) (norm_nonneg _)
    set t := D' * (1 + ‖z‖)
    have ht : 0 < t := by positivity
    have hw : ∀ i, (t ^ A)⁻¹ ≤ adeleWeight L A (y i) := by
      intro i
      have h0 := norm_nonneg (homeomorphMixedSpace K (y i).1)
      have hle : 1 + ‖homeomorphMixedSpace K (y i).1‖ ≤ t := by
        have : t = D' + D' * ‖z‖ := by simp only [t]; ring
        linarith [hyz i]
      unfold adeleWeight
      rw [if_pos (hy i)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle A)
    have hprod : (t ^ (N * A))⁻¹ ≤ ∏ i, adeleWeight L A (y i) := by
      calc (t ^ (N * A))⁻¹ = ∏ _i : ι, (t ^ A)⁻¹ := by
            rw [Finset.prod_const, Finset.card_univ, inv_pow, ← pow_mul, mul_comm]
        _ ≤ _ := Finset.prod_le_prod (fun _ _ ↦ by positivity) fun i _ ↦ hw i
    calc ‖φ z‖ ≤ P * ((1 + ‖z‖) ^ (N * A))⁻¹ := hφ z
      _ = P * D' ^ (N * A) * (t ^ (N * A))⁻¹ := by
          have hz : (1 + ‖z‖) ^ (N * A) ≠ 0 := by positivity
          have hD : D' ^ (N * A) ≠ 0 := by positivity
          simp only [t, mul_pow]
          field_simp
      _ ≤ P * D' ^ (N * A) * ∏ i, adeleWeight L A (y i) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
  · rw [if_neg hm', mul_zero, norm_zero]
    exact hR0
end GlobalTheory.CompanionTheory.EpConvB
