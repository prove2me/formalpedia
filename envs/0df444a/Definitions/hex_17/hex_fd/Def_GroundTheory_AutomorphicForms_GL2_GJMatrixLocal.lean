-- Prove2me | Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
-- name    : GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:56:23.311966+00:00
-- url     : https://prove2.me/theorems/17fd94b1-ad00-5f8b-a271-74129ac995ac
-- title:
--   GJMatrix Local
-- statement:
--   Definitions and structural lemmas for GJMatrix Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixLocal.lean

import Mathlib
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ba.hex_50.Thm_GroundTheory_Automorphic_GJMatrix_addChar_sum
import Theorems.hex_04.hex_15.Thm_GroundTheory_Automorphic_GJMatrix_cosetInd_apply
import Theorems.hex_74.hex_a5.Thm_GroundTheory_Automorphic_GJMatrix_exists_eq_sum_prod_cosetInd
import Theorems.hex_42.hex_d8.Thm_GroundTheory_Automorphic_GJMatrix_measurePreserving_matrixCoord
import Theorems.hex_41.hex_51.Thm_GroundTheory_Automorphic_GJMatrix_trace_mul_eq_sum
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_ca.hex_30.Thm_GroundTheory_LocalField_isLocallyConstant_of_add_valBall
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall
import Theorems.hex_aa.hex_65.Thm_GroundTheory_LocalField_localFourier_mem_schwartzBruhat
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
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
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
namespace GroundTheory.Automorphic.GJMatrix
open GroundTheory.LocalField GroundTheory.Automorphic.GodementJacquet MeasureTheory Measure Filter Topology Matrix
noncomputable section
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
section Space
variable (F) {ι : Type*} [Fintype ι]
def localSchwartzBruhatPi : Submodule ℂ ((ι → F) → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.comp (c • ·), hf.2.comp_left (smul_zero c)⟩
variable {F}
def localTensor (g : ι → F → ℂ) : (ι → F) → ℂ :=
  fun x ↦ ∏ i, g i (x i)
theorem localTensor_mem {g : ι → F → ℂ} (hg : ∀ i, g i ∈ schwartzBruhat F) :
    localTensor g ∈ localSchwartzBruhatPi F := by
  refine ⟨?_, ?_⟩
  · have : localTensor g = ∏ i, fun x : ι → F ↦ g i (x i) := by
      funext x
      simp only [localTensor, Finset.prod_apply]
    rw [this]
    exact Finset.prod_induction _ IsLocallyConstant (fun _ _ ha hb ↦ ha.mul hb)
      (IsLocallyConstant.const 1) fun i _ ↦ (hg i).1.comp_continuous (continuous_apply i)
  · refine HasCompactSupport.intro (isCompact_univ_pi fun i ↦ (hg i).2.isCompact) fun x hx ↦ ?_
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)
theorem cosetInd_valBall_mem (N : ℤ) (a : F) : cosetInd (valBall F N) a ∈ schwartzBruhat F := by
  classical
  refine ⟨isLocallyConstant_of_add_valBall (N := N) fun x h hh ↦ ?_, ?_⟩
  · rw [cosetInd_apply, cosetInd_apply, add_sub_right_comm x h a,
      AddSubgroup.add_mem_cancel_right _ hh]
  · refine HasCompactSupport.intro ((isCompact_valBall N).image (continuous_const_add a))
      fun x hx ↦ ?_
    rw [cosetInd_apply, if_neg]
    intro hxa
    exact hx ⟨x - a, hxa, add_sub_cancel a x⟩
theorem localSchwartzBruhatPi_eq_span :
    localSchwartzBruhatPi F (ι := ι) = Submodule.span ℂ (Set.range fun p : ℤ × (ι → F) ↦
      localTensor fun i ↦ cosetInd (valBall F p.1) (p.2 i)) := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hopen : ∀ H ∈ Set.range (valBall F), IsOpen (H : Set F) := by
      rintro _ ⟨N, rfl⟩
      exact isOpen_valBall N
    have hbasis : ∀ W ∈ 𝓝 (0 : F), ∃ H ∈ Set.range (valBall F), (H : Set F) ⊆ W := by
      intro W hW
      obtain ⟨N, -, hN⟩ := hasBasis_nhds_zero_valBall.mem_iff.mp hW
      exact ⟨_, ⟨N, rfl⟩, hN⟩
    obtain ⟨_, ⟨N, rfl⟩, s, hs⟩ := exists_eq_sum_prod_cosetInd hopen hbasis hf.1 hf.2
    rw [hs]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(N, a), rfl⟩)
  · rintro _ ⟨p, rfl⟩
    exact localTensor_mem fun i ↦ cosetInd_valBall_mem p.1 (p.2 i)
end Space
section Fourier
variable [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Fintype ι] (ψ : AddChar F Circle)
def localMeasurePi : Measure (ι → F) :=
  Measure.pi fun _ ↦ selfDualMeasure ψ
instance : (localMeasurePi ψ (ι := ι)).IsAddHaarMeasure := by
  unfold localMeasurePi
  infer_instance
def localFourierPi (f : (ι → F) → ℂ) (y : ι → F) : ℂ :=
  ∫ x, f x * (ψ (∑ i, x i * y i) : ℂ) ∂localMeasurePi ψ
variable {ψ}
theorem integrable_of_mem_localSchwartzBruhatPi {f : (ι → F) → ℂ}
    (hf : f ∈ localSchwartzBruhatPi F) : Integrable f (localMeasurePi ψ) :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2
theorem localFourierPi_smul (c : ℂ) (f : (ι → F) → ℂ) :
    localFourierPi ψ (c • f) = c • localFourierPi ψ f := by
  funext y
  simp only [localFourierPi, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _
theorem localFourierPi_zero : localFourierPi ψ (0 : (ι → F) → ℂ) = 0 := by
  funext y
  simp [localFourierPi]
theorem localFourierPi_localTensor (g : ι → F → ℂ) :
    localFourierPi ψ (localTensor g) =
      localTensor fun i ↦ localFourier (selfDualMeasure ψ) ψ (g i) := by
  funext y
  have h := integral_fintype_prod_eq_prod (μ := fun _ : ι ↦ selfDualMeasure ψ)
    (fun i x ↦ g i x * (ψ (x * y i) : ℂ))
  rw [localFourierPi, localTensor]
  simp only [localFourier]
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [localTensor]
  rw [addChar_sum ψ Finset.univ fun i ↦ x i * y i, ← Finset.prod_mul_distrib]
variable (hψ : Continuous ψ)
include hψ
omit [MeasurableSpace F] [BorelSpace F] in
theorem continuous_char_sum_mul (y : ι → F) :
    Continuous fun x : ι → F ↦ (ψ (∑ i, x i * y i) : ℂ) :=
  continuous_subtype_val.comp (hψ.comp
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const))
theorem integrable_mul_char_sum {f : (ι → F) → ℂ} (hf : Integrable f (localMeasurePi ψ))
    (y : ι → F) :
    Integrable (fun x ↦ f x * (ψ (∑ i, x i * y i) : ℂ)) (localMeasurePi ψ) :=
  hf.mono (hf.1.mul (continuous_char_sum_mul hψ y).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
theorem localFourierPi_add {f g : (ι → F) → ℂ} (hf : Integrable f (localMeasurePi ψ))
    (hg : Integrable g (localMeasurePi ψ)) :
    localFourierPi ψ (f + g) = localFourierPi ψ f + localFourierPi ψ g := by
  funext y
  simp only [localFourierPi, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_char_sum hψ hf y) (integrable_mul_char_sum hψ hg y)
variable (hψ1 : ψ ≠ 1)
include hψ1
theorem localFourierPi_mem {f : (ι → F) → ℂ} (hf : f ∈ localSchwartzBruhatPi F) :
    localFourierPi ψ f ∈ localSchwartzBruhatPi F := by
  rw [localSchwartzBruhatPi_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨N, a⟩, rfl⟩ := hg
    rw [localFourierPi_localTensor]
    exact localTensor_mem fun i ↦
      localFourier_mem_schwartzBruhat _ hψ hψ1 (cosetInd_valBall_mem N (a i))
  | zero => rw [localFourierPi_zero]; exact zero_mem _
  | add g h hg hh ihg ihh =>
    rw [← localSchwartzBruhatPi_eq_span] at hg hh
    rw [localFourierPi_add hψ (integrable_of_mem_localSchwartzBruhatPi hg)
      (integrable_of_mem_localSchwartzBruhatPi hh)]
    exact add_mem ihg ihh
  | smul c g _ ih =>
    rw [localFourierPi_smul]
    exact Submodule.smul_mem _ c ih
end Fourier
section Matrix
variable {n : ℕ}
omit [Field F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in

theorem isSchwartzBruhat_iff_comp_symm (Φ : Matrix (Fin n) (Fin n) F → ℂ) :
    IsSchwartzBruhat Φ ↔
      Φ ∘ (matrixCoordHomeomorph (Fin n) F).symm ∈ localSchwartzBruhatPi F := by
  set e := matrixCoordHomeomorph (Fin n) F
  have hΦ : Φ = (Φ ∘ e.symm) ∘ e := by
    funext x
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  constructor
  · rintro ⟨hlc, hcs⟩
    exact ⟨hlc.comp_continuous e.symm.continuous, hcs.comp_homeomorph e.symm⟩
  · rintro ⟨hlc, hcs⟩
    rw [hΦ]
    exact ⟨hlc.comp_continuous e.continuous, hcs.comp_homeomorph e⟩
variable [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle)
def localMatrixFourier (Φ : Matrix (Fin n) (Fin n) F → ℂ) (y : Matrix (Fin n) (Fin n) F) : ℂ :=
  ∫ x, Φ x * (ψ (trace (x * y)) : ℂ) ∂matrixMeasure (selfDualMeasure ψ)
theorem localMatrixFourier_eq (Φ : Matrix (Fin n) (Fin n) F → ℂ) (y : Matrix (Fin n) (Fin n) F) :
    localMatrixFourier ψ Φ y =
      localFourierPi ψ (Φ ∘ (matrixCoordHomeomorph (Fin n) F).symm) (matrixCoordT y) := by
  set e := matrixCoordHomeomorph (Fin n) F
  rw [localFourierPi, localMeasurePi, ← (measurePreserving_matrixCoord (n := Fin n)
    (selfDualMeasure ψ)).integral_comp e.measurableEmbedding, localMatrixFourier]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, trace_mul_eq_sum]
  rfl
theorem _root_.GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.localMatrixFourier
    {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {Φ : Matrix (Fin n) (Fin n) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) : IsSchwartzBruhat (GJMatrix.localMatrixFourier ψ Φ) := by
  have hG := localFourierPi_mem hψ hψ1 ((isSchwartzBruhat_iff_comp_symm Φ).mp hΦ)
  have he : GJMatrix.localMatrixFourier ψ Φ =
      localFourierPi ψ (Φ ∘ (matrixCoordHomeomorph (Fin n) F).symm) ∘
        matrixCoordTHomeomorph (Fin n) F := by
    funext y
    rw [localMatrixFourier_eq]
    rfl
  rw [he]
  exact ⟨hG.1.comp_continuous (matrixCoordTHomeomorph (Fin n) F).continuous,
    hG.2.comp_homeomorph (matrixCoordTHomeomorph (Fin n) F)⟩
end Matrix
end
end GroundTheory.Automorphic.GJMatrix


