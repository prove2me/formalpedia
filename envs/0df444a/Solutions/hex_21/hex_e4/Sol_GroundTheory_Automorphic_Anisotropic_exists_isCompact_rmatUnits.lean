-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.exists_isCompact_rmatUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:38:05.976085+00:00
-- url     : https://prove2.me/submissions/80b589f8-83e2-4670-b612-2e1355471aa3

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
import Theorems.hex_8b.hex_31.Thm_GroundTheory_Automorphic_Anisotropic_lmat_mul_rmat
import Theorems.hex_bd.hex_1a.Thm_GroundTheory_Automorphic_Anisotropic_lmat_baseMap
import Theorems.hex_fa.hex_22.Thm_GroundTheory_Automorphic_Anisotropic_rmatUnits_val
import Theorems.hex_6b.hex_95.Thm_GroundTheory_Automorphic_Anisotropic_exists_pos_le_height_rmatUnits
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_d9.hex_a0.Thm_GroundTheory_Automorphic_Anisotropic_baseMap_baseBasis
import Theorems.hex_75.hex_e7.Thm_GroundTheory_Automorphic_Anisotropic_exists_isCompact_centralizer_reduction
import Theorems.hex_62.hex_20.Thm_GroundTheory_Automorphic_Anisotropic_exists_rmat_eq
import Theorems.hex_19.hex_75.Thm_GroundTheory_Automorphic_Anisotropic_rmatHom_apply
import Theorems.hex_44.hex_47.Thm_GroundTheory_Automorphic_Anisotropic_rmat_baseMap
import Theorems.hex_27.hex_fc.Thm_GroundTheory_Automorphic_Anisotropic_rmat_injective
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Anisotropic.rmatHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable [NumberField K] {D : Type*} [DivisionRing D] [Algebra K D] {d : ℕ} (b : Basis (Fin d) K D)
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution :
    ∃ C : Set (GL (Fin d) 𝔸[K]), IsCompact C ∧ ∀ x ∈ normOneUnits b,
      ∃ ξ : (K ⊗[K] D)ˣ, rmatUnits b 𝔸[K] ((rationalUnits' ξ)⁻¹ * x) ∈ C := by
  classical
  obtain ⟨ε, hε, hh⟩ := exists_pos_le_height_rmatUnits b
  let L : Fin d → Matrix (Fin d) (Fin d) K := fun j => lmat b K (baseBasis b K j)
  let G : Subgroup (AdelicGLn.AdelicGL K d) :=
    ((rmatUnits b 𝔸[K]).comp (normOneUnits b).subtype).range
  have hG1 : G ≤ Reduction.normOneGL K d := by
    rintro _ ⟨x, rfl⟩
    exact x.2
  have hGL : G ≤ adelicCentralizer L := by
    rintro _ ⟨x, rfl⟩ j
    change _ * (L j).map (Algebra.ofId K 𝔸[K]) = (L j).map (Algebra.ofId K 𝔸[K]) * _
    simp only [L, ← lmat_baseMap, baseMap_baseBasis, MonoidHom.comp_apply, Subgroup.coe_subtype,
      rmatUnits_val]
    exact (lmat_mul_rmat b 𝔸[K] _ _).symm
  obtain ⟨C, hC, hred⟩ := exists_isCompact_centralizer_reduction L G hG1 hGL hε
    (by rintro _ ⟨x, rfl⟩ ξv hξ; exact hh x x.2 ξv hξ)
  refine ⟨C, hC, fun x hx => ?_⟩
  obtain ⟨γ, hγ, hγC⟩ := hred _ ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨ξ₀, h₀⟩ := exists_rmat_eq b K (γ : Matrix (Fin d) (Fin d) K) fun j => (hγ j).symm
  obtain ⟨ξ₁, h₁⟩ := exists_rmat_eq b K (↑γ⁻¹ : Matrix (Fin d) (Fin d) K) fun j => by
    symm
    calc (↑γ⁻¹ : Matrix (Fin d) (Fin d) K) * L j = ↑γ⁻¹ * (L j * ↑γ) * ↑γ⁻¹ := by
          simp [mul_assoc]
      _ = ↑γ⁻¹ * (↑γ * L j) * ↑γ⁻¹ := by rw [hγ]
      _ = L j * ↑γ⁻¹ := by simp
  have e1 : ξ₀ * ξ₁ = 1 := rmat_injective b K (by rw [rmat_mul, rmat_one, h₀, h₁, γ.mul_inv])
  have e2 : ξ₁ * ξ₀ = 1 := rmat_injective b K (by rw [rmat_mul, rmat_one, h₀, h₁, γ.inv_mul])
  refine ⟨⟨ξ₀, ξ₁, e1, e2⟩, ?_⟩
  have e : rmatUnits b 𝔸[K] (rationalUnits' ⟨ξ₀, ξ₁, e1, e2⟩) = AdelicGLn.diagonal K d γ := by
    ext : 1
    rw [rmatUnits_val]
    show rmat b 𝔸[K] (baseMap (Algebra.ofId K 𝔸[K]) ξ₀) = _
    rw [rmat_baseMap, h₀]
    rfl
  rw [map_mul, map_inv, e]
  exact hγC
end GroundTheory.Automorphic.Anisotropic
