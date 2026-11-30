-- Prove2me | Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
-- name    : GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:57:45.469296+00:00
-- url     : https://prove2.me/theorems/aa79fbf4-a6b3-5911-932a-31744f18f652
-- title:
--   Has Moderate Growth Zero
-- statement:
--   Definitions and structural lemmas for Has Moderate Growth Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/HasModerateGrowthZero.lean

import Mathlib
import Definitions.hex_a0.hex_43.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ArchSliceUAction
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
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
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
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
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
set_option linter.unusedSectionVars false
def IsLeftInvariant (φ : AdelicGLn.AdelicGL K n → ℂ) : Prop :=
  ∀ (γ : GL (Fin n) K) (g : AdelicGLn.AdelicGL K n), φ (AdelicGLn.diagonal K n γ * g) = φ g
def IsSmooth (φ : AdelicGLn.AdelicGL K n → ℂ) : Prop :=
  IsArchSmooth φ ∧
    ∀ g, ∀ᶠ y in 𝓝 (1 : AdelicGLn.FiniteAdelicGL K n), φ (g * finEmb K n y) = φ g
def IsKFinite (φ : AdelicGLn.AdelicGL K n → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ
    (range fun k : (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
      rightTranslate (k : AdelicGLn.AdelicGL K n) φ))
def IsZFinite (φ : archSmooth K n) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ
    ((fun z => uAction z φ) '' ((isExpLieAlgebra K n).centerU : Set (UEnv K n))))
def HasModerateGrowth (φ : AdelicGLn.AdelicGL K n → ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ g, ‖φ g‖ ≤ C * height g ^ N
structure IsAutomorphicForm (φ : AdelicGLn.AdelicGL K n → ℂ) : Prop where
  isLeftInvariant : IsLeftInvariant φ
  isSmooth : IsSmooth φ
  isKFinite : IsKFinite φ
  isZFinite : IsZFinite ⟨φ, isSmooth.1⟩
  hasModerateGrowth : HasModerateGrowth φ
section Closure
variable {φ ψ : AdelicGLn.AdelicGL K n → ℂ}
theorem isLeftInvariant_zero : IsLeftInvariant (0 : AdelicGLn.AdelicGL K n → ℂ) := fun _ _ => rfl
theorem IsLeftInvariant.add (hφ : IsLeftInvariant φ) (hψ : IsLeftInvariant ψ) :
    IsLeftInvariant (φ + ψ) := fun γ g => by simp [hφ γ g, hψ γ g]
theorem IsLeftInvariant.smul (c : ℂ) (hφ : IsLeftInvariant φ) : IsLeftInvariant (c • φ) :=
  fun γ g => by simp [hφ γ g]
theorem isSmooth_zero : IsSmooth (0 : AdelicGLn.AdelicGL K n → ℂ) :=
  ⟨(archSmooth K n).zero_mem, fun _ => Eventually.of_forall fun _ => rfl⟩
theorem IsSmooth.add (hφ : IsSmooth φ) (hψ : IsSmooth ψ) : IsSmooth (φ + ψ) :=
  ⟨(archSmooth K n).add_mem hφ.1 hψ.1, fun g => ((hφ.2 g).and (hψ.2 g)).mono fun y hy => by
    simp [hy.1, hy.2]⟩
theorem IsSmooth.smul (c : ℂ) (hφ : IsSmooth φ) : IsSmooth (c • φ) :=
  ⟨(archSmooth K n).smul_mem c hφ.1, fun g => (hφ.2 g).mono fun y hy => by simp [hy]⟩
theorem isKFinite_zero : IsKFinite (0 : AdelicGLn.AdelicGL K n → ℂ) := by
  unfold IsKFinite
  have : Submodule.span ℂ (range fun k : (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
      rightTranslate (k : AdelicGLn.AdelicGL K n) (0 : AdelicGLn.AdelicGL K n → ℂ)) ≤ ⊥ :=
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; simp; rfl)
  exact Submodule.finiteDimensional_of_le this
theorem IsKFinite.add (hφ : IsKFinite φ) (hψ : IsKFinite ψ) : IsKFinite (φ + ψ) := by
  unfold IsKFinite at *
  have hle : Submodule.span ℂ
      (range fun k : (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
        rightTranslate (k : AdelicGLn.AdelicGL K n) (φ + ψ)) ≤
      Submodule.span ℂ (range fun k : (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
        rightTranslate (k : AdelicGLn.AdelicGL K n) φ) ⊔
      Submodule.span ℂ (range fun k : (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
        rightTranslate (k : AdelicGLn.AdelicGL K n) ψ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle
theorem IsKFinite.smul (c : ℂ) (hφ : IsKFinite φ) : IsKFinite (c • φ) := by
  unfold IsKFinite at *
  have hle : Submodule.span ℂ
      (range fun k : (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
        rightTranslate (k : AdelicGLn.AdelicGL K n) (c • φ)) ≤
      Submodule.span ℂ (range fun k : (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
        rightTranslate (k : AdelicGLn.AdelicGL K n) φ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle
theorem isZFinite_zero : IsZFinite (0 : archSmooth K n) := by
  unfold IsZFinite
  have : Submodule.span ℂ ((fun z => uAction z (0 : archSmooth K n)) ''
      ((isExpLieAlgebra K n).centerU : Set (UEnv K n))) ≤ ⊥ :=
    Submodule.span_le.2 (by rintro _ ⟨z, -, rfl⟩; simp)
  exact Submodule.finiteDimensional_of_le this
theorem IsZFinite.add {φ ψ : archSmooth K n} (hφ : IsZFinite φ) (hψ : IsZFinite ψ) :
    IsZFinite (φ + ψ) := by
  unfold IsZFinite at *
  have hle : Submodule.span ℂ ((fun z => uAction z (φ + ψ)) ''
        ((isExpLieAlgebra K n).centerU : Set (UEnv K n))) ≤
      Submodule.span ℂ ((fun z => uAction z φ) ''
        ((isExpLieAlgebra K n).centerU : Set (UEnv K n))) ⊔
      Submodule.span ℂ ((fun z => uAction z ψ) ''
        ((isExpLieAlgebra K n).centerU : Set (UEnv K n))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    simp only [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨z, hz, rfl⟩)
      (Submodule.subset_span ⟨z, hz, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle
theorem IsZFinite.smul (c : ℂ) {φ : archSmooth K n} (hφ : IsZFinite φ) : IsZFinite (c • φ) := by
  unfold IsZFinite at *
  have hle : Submodule.span ℂ ((fun z => uAction z (c • φ)) ''
        ((isExpLieAlgebra K n).centerU : Set (UEnv K n))) ≤
      Submodule.span ℂ ((fun z => uAction z φ) ''
        ((isExpLieAlgebra K n).centerU : Set (UEnv K n))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    simp only [map_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨z, hz, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle
theorem hasModerateGrowth_zero : HasModerateGrowth (0 : AdelicGLn.AdelicGL K n → ℂ) :=
  ⟨0, 0, fun g => by simp⟩
theorem HasModerateGrowth.add (hφ : HasModerateGrowth φ) (hψ : HasModerateGrowth ψ) :
    HasModerateGrowth (φ + ψ) := by
  obtain ⟨C₁, N₁, h₁⟩ := hφ
  obtain ⟨C₂, N₂, h₂⟩ := hψ
  refine ⟨|C₁| + |C₂|, max N₁ N₂, fun g => ?_⟩
  have hg := one_le_height g
  have e₁ : height g ^ N₁ ≤ height g ^ max N₁ N₂ := pow_le_pow_right₀ hg (le_max_left _ _)
  have e₂ : height g ^ N₂ ≤ height g ^ max N₁ N₂ := pow_le_pow_right₀ hg (le_max_right _ _)
  have p₁ : 0 ≤ height g ^ N₁ := pow_nonneg (height_pos g).le _
  have p₂ : 0 ≤ height g ^ N₂ := pow_nonneg (height_pos g).le _
  calc ‖(φ + ψ) g‖ ≤ ‖φ g‖ + ‖ψ g‖ := norm_add_le _ _
    _ ≤ C₁ * height g ^ N₁ + C₂ * height g ^ N₂ := add_le_add (h₁ g) (h₂ g)
    _ ≤ |C₁| * height g ^ max N₁ N₂ + |C₂| * height g ^ max N₁ N₂ :=
        add_le_add
          (le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) p₁)
            (mul_le_mul_of_nonneg_left e₁ (abs_nonneg _)))
          (le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) p₂)
            (mul_le_mul_of_nonneg_left e₂ (abs_nonneg _)))
    _ = (|C₁| + |C₂|) * height g ^ max N₁ N₂ := by ring
theorem HasModerateGrowth.smul (c : ℂ) (hφ : HasModerateGrowth φ) : HasModerateGrowth (c • φ) := by
  obtain ⟨C, N, h⟩ := hφ
  refine ⟨‖c‖ * C, N, fun g => ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h g) (norm_nonneg c)
theorem archSmooth_mk_add (hφ : IsArchSmooth φ) (hψ : IsArchSmooth ψ) :
    (⟨φ + ψ, (archSmooth K n).add_mem hφ hψ⟩ : archSmooth K n) = ⟨φ, hφ⟩ + ⟨ψ, hψ⟩ :=
  Subtype.ext rfl
theorem archSmooth_mk_smul (c : ℂ) (hφ : IsArchSmooth φ) :
    (⟨c • φ, (archSmooth K n).smul_mem c hφ⟩ : archSmooth K n) = c • ⟨φ, hφ⟩ :=
  Subtype.ext rfl
theorem IsAutomorphicForm.add (hφ : IsAutomorphicForm φ) (hψ : IsAutomorphicForm ψ) :
    IsAutomorphicForm (φ + ψ) where
  isLeftInvariant := hφ.isLeftInvariant.add hψ.isLeftInvariant
  isSmooth := hφ.isSmooth.add hψ.isSmooth
  isKFinite := hφ.isKFinite.add hψ.isKFinite
  isZFinite := by
    have := hφ.isZFinite.add hψ.isZFinite
    rwa [← archSmooth_mk_add] at this
  hasModerateGrowth := hφ.hasModerateGrowth.add hψ.hasModerateGrowth
theorem IsAutomorphicForm.smul (c : ℂ) (hφ : IsAutomorphicForm φ) : IsAutomorphicForm (c • φ) where
  isLeftInvariant := hφ.isLeftInvariant.smul c
  isSmooth := hφ.isSmooth.smul c
  isKFinite := hφ.isKFinite.smul c
  isZFinite := by
    have := hφ.isZFinite.smul c
    rwa [← archSmooth_mk_smul] at this
  hasModerateGrowth := hφ.hasModerateGrowth.smul c
theorem isAutomorphicForm_zero : IsAutomorphicForm (0 : AdelicGLn.AdelicGL K n → ℂ) :=
  ⟨isLeftInvariant_zero, isSmooth_zero, isKFinite_zero, isZFinite_zero, hasModerateGrowth_zero⟩
end Closure
variable (K n) in

def automorphicForms : Submodule ℂ (AdelicGLn.AdelicGL K n → ℂ) where
  carrier := {φ | IsAutomorphicForm φ}
  zero_mem' := isAutomorphicForm_zero
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' c _ hφ := hφ.smul c
end AutomorphicForm
end
end GroundTheory.Automorphic


