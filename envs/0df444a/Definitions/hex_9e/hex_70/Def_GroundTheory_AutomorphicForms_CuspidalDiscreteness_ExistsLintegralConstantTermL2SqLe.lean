-- Prove2me | Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T08:59:01.871857+00:00
-- url     : https://prove2.me/theorems/9e70e0cf-c90d-5bfc-a0ef-abfb5081aea5
-- title:
--   Exists Lintegral Constant Term L2 Sq Le
-- statement:
--   Definitions and structural lemmas for Exists Lintegral Constant Term L2 Sq Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsLintegralConstantTermL2SqLe.lean

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_fa.hex_34.Thm_GroundTheory_Automorphic_AutomorphicForm_measurableSet_unipFundamentalDomain
import Theorems.hex_0f.hex_6f.Thm_GroundTheory_Automorphic_AutomorphicForm_unipMeasure_unipFundamentalDomain
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_6f.hex_c4.Thm_GroundTheory_Automorphic_Reduction_isMulRightInvariant_normOneGL
import Theorems.hex_d9.hex_7d.Thm_GroundTheory_Automorphic_Reduction_mem_normOneGL
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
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
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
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
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem det_unipMatrix {r : ℕ} {R : Type*} [CommRing R] (X : UPos n r → R) :
    (unipMatrix X).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    have h : ¬ ((i : ℕ) < r ∧ r ≤ (i : ℕ)) := by omega
    simp [unipMatrix, blockEntry_apply, h]
  · intro i j hij
    have hji : (j : ℕ) < i := hij
    have h1 : i ≠ j := fun h => by rw [h] at hji; exact lt_irrefl _ hji
    have h2 : ¬ ((i : ℕ) < r ∧ r ≤ (j : ℕ)) := by omega
    simp [unipMatrix, blockEntry_apply, h1, h2]
theorem unipGL_mem_normOneGL {r : ℕ} (X : UPos n r → 𝔸[K]) :
    unipGL X ∈ normOneGL K n := by
  have h1 : AdelicGLn.det K n (unipGL X) = 1 :=
    Units.ext (by rw [AdelicGLn.coe_det, coe_unipGL, det_unipMatrix, Units.val_one])
  rw [mem_normOneGL, h1, map_one]
  rfl
variable (K n) in

def unipOne (r : ℕ) (X : UPos n r → 𝔸[K]) : normOneGL K n :=
  ⟨unipGL X, unipGL_mem_normOneGL X⟩
@[simp] theorem coe_unipOne (r : ℕ) (X : UPos n r → 𝔸[K]) :
    (unipOne K n r X : AdelicGLn.AdelicGL K n) = unipGL X := rfl
theorem continuous_unipOne (r : ℕ) : Continuous (unipOne K n r) :=
  continuous_induced_rng.2 continuous_unipGL
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => rationalGLOne K n
instance (r : ℕ) : SigmaFinite (unipMeasure K n r) := by
  unfold unipMeasure
  infer_instance
theorem lintegral_lift_le {T : Set (normOneGL K n)}
    (hT : IsCompact T) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ψ : Lp ℂ 2 (quotientMeasure Γ₁ μ),
      (∫⁻ y in T, ‖ψ (mk Γ₁ y)‖ₑ ∂μ) ^ 2 ≤ C * ‖ψ‖ₑ ^ 2 := by
  obtain ⟨N, hN⟩ := exists_encard_le_of_isCompact Γ₁ hT
  refine ⟨μ T * N, ENNReal.mul_ne_top hT.measure_lt_top.ne (by simp), fun ψ => ?_⟩
  have h := L2Kernel.lintegral_mul_sq_le (μ.restrict T) (f := fun _ => 1)
    (g := fun y => ‖ψ (mk Γ₁ y)‖ₑ) aemeasurable_const
    (stronglyMeasurable_lift Γ₁ μ ψ).measurable.enorm.aemeasurable
  simp only [one_mul, one_pow, lintegral_const, Measure.restrict_apply_univ] at h
  refine h.trans ?_
  rw [mul_assoc]
  gcongr
  exact lintegral_lift_sq_le Γ₁ μ ψ hT.measurableSet hN
theorem ae_of_forall_isCompact {p : normOneGL K n → Prop}
    (h : ∀ S : Set (normOneGL K n), IsCompact S → ∀ᵐ y ∂μ.restrict S, p y) : ∀ᵐ y ∂μ, p y := by
  have : ∀ᵐ y ∂μ.restrict (⋃ k, compactCovering (normOneGL K n) k), p y :=
    (ae_restrict_iUnion_iff _ _).2 fun k => h _ (isCompact_compactCovering _ k)
  rwa [iUnion_compactCovering, Measure.restrict_univ] at this
theorem continuous_unipOne_mul (r : ℕ) :
    Continuous fun p : (UPos n r → 𝔸[K]) × normOneGL K n => unipOne K n r p.1 * p.2 :=
  ((continuous_unipOne r).comp continuous_fst).mul continuous_snd
theorem setLIntegral_mul_left (F : normOneGL K n → ℝ≥0∞) (g : normOneGL K n)
    {S : Set (normOneGL K n)} (hS : IsCompact S) :
    ∫⁻ y in S, F (g * y) ∂μ = ∫⁻ z in (g * ·) '' S, F z ∂μ := by
  have hS' : MeasurableSet ((g * ·) '' S) := (hS.image (continuous_const_mul g)).measurableSet
  rw [← lintegral_indicator hS.measurableSet, ← lintegral_indicator hS']
  refine Eq.trans ?_ (lintegral_mul_left_eq_self (fun z => ((g * ·) '' S).indicator F z) g)
  congr 1
  ext y
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy, indicator_of_mem (mem_image_of_mem _ hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem]
    rintro ⟨y', hy', h⟩
    exact hy (mul_left_cancel h ▸ hy')
theorem exists_lintegral_unip_sq_le (r : ℕ) {S : Set (normOneGL K n)} (hS : IsCompact S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : Lp ℂ 2 (quotientMeasure Γ₁ μ),
      (∫⁻ y in S, ∫⁻ X in unipFundamentalDomain K n r,
        ‖φ (mk Γ₁ (unipOne K n r X * y))‖ₑ ∂unipMeasure K n r ∂μ) ^ 2 ≤ C * ‖φ‖ₑ ^ 2 := by
  obtain ⟨D', hD'c, hDD'⟩ := exists_isCompact_superset_unipFundamentalDomain (K := K) (n := n)
    (r := r)
  set T := (fun p : (UPos n r → 𝔸[K]) × normOneGL K n => unipOne K n r p.1 * p.2) '' (D' ×ˢ S)
  have hT : IsCompact T := (hD'c.prod hS).image (continuous_unipOne_mul r)
  obtain ⟨C, hC, hCφ⟩ := lintegral_lift_le μ hT
  refine ⟨C, hC, fun φ => le_trans (pow_le_pow_left₀ zero_le ?_ 2) (hCφ φ)⟩
  have hmeas : Measurable fun p : (UPos n r → 𝔸[K]) × normOneGL K n =>
      ‖φ (mk Γ₁ (unipOne K n r p.1 * p.2))‖ₑ :=
    ((Lp.stronglyMeasurable φ).measurable.comp ((measurable_mk Γ₁).comp
      (continuous_unipOne_mul r).measurable)).enorm
  have hswap : ∫⁻ y in S, ∫⁻ X in unipFundamentalDomain K n r,
        ‖φ (mk Γ₁ (unipOne K n r X * y))‖ₑ ∂unipMeasure K n r ∂μ =
      ∫⁻ X in unipFundamentalDomain K n r, ∫⁻ y in S,
        ‖φ (mk Γ₁ (unipOne K n r X * y))‖ₑ ∂μ ∂unipMeasure K n r := by
    refine lintegral_lintegral_swap ?_
    exact (hmeas.comp measurable_swap).aemeasurable
  rw [hswap]
  calc ∫⁻ X in unipFundamentalDomain K n r, ∫⁻ y in S,
        ‖φ (mk Γ₁ (unipOne K n r X * y))‖ₑ ∂μ ∂unipMeasure K n r
      ≤ ∫⁻ _ in unipFundamentalDomain K n r, ∫⁻ y in T, ‖φ (mk Γ₁ y)‖ₑ ∂μ ∂unipMeasure K n r := by
        refine setLIntegral_mono' measurableSet_unipFundamentalDomain fun X hX => ?_
        rw [setLIntegral_mul_left μ (fun z => ‖φ (mk Γ₁ z)‖ₑ) (unipOne K n r X) hS]
        refine lintegral_mono_set ?_
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨(X, y), ⟨hDD' hX, hy⟩, rfl⟩
    _ = ∫⁻ y in T, ‖φ (mk Γ₁ y)‖ₑ ∂μ := by
        rw [setLIntegral_const, unipMeasure_unipFundamentalDomain, mul_one]
variable (K n) in

def ctFun (r : ℕ) (F : RightCosetSpace Γ₁ → ℂ) (y : normOneGL K n) : ℂ :=
  ∫ X in unipFundamentalDomain K n r, F (mk Γ₁ (unipOne K n r X * y)) ∂unipMeasure K n r
def constantTermL2 (r : ℕ) (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) (y : normOneGL K n) : ℂ :=
  ctFun K n r φ y
theorem ae_ae_unip_notMem {Z : Set (RightCosetSpace Γ₁)} (hZ : quotientMeasure Γ₁ μ Z = 0)
    (r : ℕ) : ∀ᵐ y ∂μ, ∀ᵐ X ∂unipMeasure K n r, mk Γ₁ (unipOne K n r X * y) ∉ Z := by
  set Z' := toMeasurable (quotientMeasure Γ₁ μ) Z
  have hZ' : quotientMeasure Γ₁ μ Z' = 0 := by rw [measure_toMeasurable]; exact hZ
  have hmeas : MeasurableSet {p : (UPos n r → 𝔸[K]) × normOneGL K n |
      mk Γ₁ (unipOne K n r p.1 * p.2) ∉ Z'} :=
    ((measurableSet_toMeasurable _ _).preimage ((measurable_mk Γ₁).comp
      (continuous_unipOne_mul r).measurable)).compl
  have h1 : ∀ᵐ X ∂unipMeasure K n r, ∀ᵐ y ∂μ, mk Γ₁ (unipOne K n r X * y) ∉ Z' := by
    refine Eventually.of_forall fun X => ?_
    rw [ae_iff]
    simp only [not_not]
    have := measure_preimage_mul μ (unipOne K n r X) (mk Γ₁ ⁻¹' Z')
    rw [(quasiMeasurePreserving_mk Γ₁ μ).preimage_null hZ'] at this
    exact this
  have h2 := (Measure.ae_ae_comm hmeas).1 h1
  filter_upwards [h2] with y hy
  filter_upwards [hy] with X hX
  exact fun h => hX (subset_toMeasurable _ _ h)
theorem ae_ctFun_congr (r : ℕ) {F F' : RightCosetSpace Γ₁ → ℂ}
    (h : F =ᵐ[quotientMeasure Γ₁ μ] F') : ∀ᵐ y ∂μ, ctFun K n r F y = ctFun K n r F' y := by
  have hZ : quotientMeasure Γ₁ μ {x | F x ≠ F' x} = 0 := ae_iff.1 h
  filter_upwards [ae_ae_unip_notMem μ hZ r] with y hy
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hy] with X hX
  simpa using hX
theorem ae_integrableOn_unip (r : ℕ) (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) :
    ∀ᵐ y ∂μ, IntegrableOn (fun X => φ (mk Γ₁ (unipOne K n r X * y)))
      (unipFundamentalDomain K n r) (unipMeasure K n r) := by
  have hmeas : Measurable fun p : (UPos n r → 𝔸[K]) × normOneGL K n =>
      ‖φ (mk Γ₁ (unipOne K n r p.1 * p.2))‖ₑ :=
    ((Lp.stronglyMeasurable φ).measurable.comp ((measurable_mk Γ₁).comp
      (continuous_unipOne_mul r).measurable)).enorm
  refine ae_of_forall_isCompact μ fun S hS => ?_
  obtain ⟨C, hC, hCφ⟩ := exists_lintegral_unip_sq_le μ r hS
  have hfin : ∫⁻ y in S, ∫⁻ X in unipFundamentalDomain K n r,
      ‖φ (mk Γ₁ (unipOne K n r X * y))‖ₑ ∂unipMeasure K n r ∂μ ≠ ⊤ := by
    refine (L2Kernel.lt_top_of_sq_lt_top ((hCφ φ).trans_lt ?_)).ne
    exact ENNReal.mul_lt_top hC.lt_top (ENNReal.pow_lt_top enorm_lt_top)
  have hm2 : Measurable fun y => ∫⁻ X in unipFundamentalDomain K n r,
      ‖φ (mk Γ₁ (unipOne K n r X * y))‖ₑ ∂unipMeasure K n r :=
    hmeas.lintegral_prod_left'
  filter_upwards [ae_lt_top' hm2.aemeasurable hfin] with y hy
  refine ⟨?_, hy⟩
  exact ((Lp.stronglyMeasurable φ).comp_measurable ((measurable_mk Γ₁).comp
    ((continuous_unipOne_mul r).comp (continuous_id.prodMk continuous_const)).measurable)).aestronglyMeasurable
theorem ae_constantTermL2_add (r : ℕ) (φ ψ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) :
    ∀ᵐ y ∂μ, constantTermL2 μ r (φ + ψ) y = constantTermL2 μ r φ y + constantTermL2 μ r ψ y := by
  filter_upwards [ae_ctFun_congr μ r (Lp.coeFn_add φ ψ), ae_integrableOn_unip μ r φ,
    ae_integrableOn_unip μ r ψ] with y h1 h2 h3
  rw [constantTermL2, h1]
  simp only [constantTermL2, ctFun, Pi.add_apply]
  exact integral_add h2 h3
theorem ae_constantTermL2_smul (r : ℕ) (c : ℂ) (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) :
    ∀ᵐ y ∂μ, constantTermL2 μ r (c • φ) y = c * constantTermL2 μ r φ y := by
  filter_upwards [ae_ctFun_congr μ r (Lp.coeFn_smul c φ)] with y h1
  rw [constantTermL2, h1, ctFun, constantTermL2, ctFun, ← integral_const_mul]
  rfl
instance isMulRightInvariant_haar : μ.IsMulRightInvariant := isMulRightInvariant_normOneGL μ
def IsCuspidalL2 (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) : Prop :=
  ∀ r : ℕ, 0 < r → r < n → constantTermL2 μ r φ =ᵐ[μ] 0
def cuspidalL2 : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ₁ μ)) where
  carrier := {φ | IsCuspidalL2 μ φ}
  zero_mem' := fun r _ _ => by
    filter_upwards [ae_ctFun_congr μ r (Lp.coeFn_zero ℂ 2 (quotientMeasure Γ₁ μ))] with y hy
    rw [constantTermL2, hy]
    simp [ctFun]
  add_mem' := fun {φ ψ} hφ hψ r hr hrn => by
    filter_upwards [ae_constantTermL2_add μ r φ ψ, hφ r hr hrn, hψ r hr hrn] with y h1 h2 h3
    rw [h1, h2, h3]
    simp
  smul_mem' := fun c φ hφ r hr hrn => by
    filter_upwards [ae_constantTermL2_smul μ r c φ, hφ r hr hrn] with y h1 h2
    rw [h1, h2]
    simp
end CuspidalSpectrum
end
end GroundTheory.Automorphic


