-- Prove2me | Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
-- name    : GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:12:40.854139+00:00
-- url     : https://prove2.me/theorems/2dc190e1-5d26-5acb-8d1d-6ab3294def7f
-- title:
--   Constant Term
-- statement:
--   Definitions and structural lemmas for Constant Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean

import Mathlib
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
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
import Theorems.hex_24.hex_a4.Thm_GroundTheory_Global_isCompact_closure_fundamentalSetInfinite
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
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
set_option linter.unusedSectionVars false
abbrev UPos (n r : ℕ) : Type := {p : Fin n × Fin n // (p.1 : ℕ) < r ∧ r ≤ (p.2 : ℕ)}
section Ring
variable {n r : ℕ} {R : Type*} [CommRing R]
def blockEntry (X : UPos n r → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if h : (i : ℕ) < r ∧ r ≤ (j : ℕ) then X ⟨(i, j), h⟩ else 0
theorem blockEntry_apply (X : UPos n r → R) (i j : Fin n) :
    blockEntry X i j = if h : (i : ℕ) < r ∧ r ≤ (j : ℕ) then X ⟨(i, j), h⟩ else 0 := rfl
theorem blockEntry_mul_blockEntry (X Y : UPos n r → R) : blockEntry X * blockEntry Y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [blockEntry_apply, blockEntry_apply]
  split_ifs with h1 h2
  · omega
  · rw [mul_zero]
  · rw [zero_mul]
  · rw [zero_mul]
theorem blockEntry_add (X Y : UPos n r → R) : blockEntry (X + Y) = blockEntry X + blockEntry Y := by
  ext i j
  simp only [blockEntry_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp
theorem blockEntry_zero : blockEntry (0 : UPos n r → R) = 0 := by
  ext i j
  simp only [blockEntry_apply, Matrix.zero_apply, Pi.zero_apply]
  split_ifs <;> rfl
def unipMatrix (X : UPos n r → R) : Matrix (Fin n) (Fin n) R := 1 + blockEntry X
theorem unipMatrix_mul (X Y : UPos n r → R) : unipMatrix X * unipMatrix Y = unipMatrix (X + Y) := by
  simp only [unipMatrix, mul_add, add_mul, one_mul, mul_one, blockEntry_mul_blockEntry, add_zero,
    blockEntry_add]
  abel
theorem unipMatrix_zero : unipMatrix (0 : UPos n r → R) = 1 := by
  simp [unipMatrix, blockEntry_zero]
def unipGL (X : UPos n r → R) : GL (Fin n) R :=
  ⟨unipMatrix X, unipMatrix (-X), by rw [unipMatrix_mul, add_neg_cancel, unipMatrix_zero],
    by rw [unipMatrix_mul, neg_add_cancel, unipMatrix_zero]⟩
@[simp] theorem coe_unipGL (X : UPos n r → R) :
    ((unipGL X : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = unipMatrix X := rfl
end Ring
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ}
theorem continuous_unipMatrix :
    Continuous (unipMatrix : (UPos n r → 𝔸[K]) → Matrix (Fin n) (Fin n) 𝔸[K]) := by
  refine continuous_const.add (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [blockEntry_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
theorem continuous_unipGL :
    Continuous (unipGL : (UPos n r → 𝔸[K]) → AdelicGLn.AdelicGL K n) :=
  Units.continuous_iff.2 ⟨continuous_unipMatrix, continuous_unipMatrix.comp continuous_neg⟩
variable (K n r)
abbrev unipMeasure : Measure (UPos n r → 𝔸[K]) := Measure.pi fun _ => GroundTheory.Global.adeleMeasure K
def unipFundamentalDomain : Set (UPos n r → 𝔸[K]) :=
  Set.univ.pi fun _ => GroundTheory.Global.fundamentalSet K
def unipLattice : AddSubgroup (UPos n r → 𝔸[K]) :=
  (AddMonoidHom.compLeft (algebraMap K 𝔸[K]).toAddMonoidHom (UPos n r)).range
variable {K n r}
instance countable_unipLattice : Countable (unipLattice K n r) := by
  have := GroundTheory.Global.countable_numberField K
  have e : (unipLattice K n r : Set (UPos n r → 𝔸[K])) =
      Set.range (AddMonoidHom.compLeft (algebraMap K 𝔸[K]).toAddMonoidHom (UPos n r)) :=
    AddMonoidHom.coe_range _
  have hc : (unipLattice K n r : Set (UPos n r → 𝔸[K])).Countable := e ▸ Set.countable_range _
  exact hc.to_subtype
theorem exists_isCompact_superset_unipFundamentalDomain :
    ∃ C, IsCompact C ∧ unipFundamentalDomain K n r ⊆ C := by
  refine ⟨Set.univ.pi fun _ => closure (GroundTheory.Global.fundamentalSetInfinite K) ×ˢ
    (GroundTheory.Global.integralFiniteAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)),
    isCompact_univ_pi fun _ => (GroundTheory.Global.isCompact_closure_fundamentalSetInfinite K).prod
      (GroundTheory.Global.isCompact_integralFiniteAdeles K), ?_⟩
  intro X hX p _
  exact ⟨subset_closure (hX p (mem_univ p)).1, (hX p (mem_univ p)).2⟩
variable (r) in

def constantTerm (φ : AdelicGLn.AdelicGL K n → ℂ) (g : AdelicGLn.AdelicGL K n) : ℂ :=
  ∫ X in unipFundamentalDomain K n r, φ (unipGL X * g) ∂unipMeasure K n r
theorem integrableOn_constantTerm {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : Continuous φ)
    (g : AdelicGLn.AdelicGL K n) :
    IntegrableOn (fun X => φ (unipGL X * g)) (unipFundamentalDomain K n r) (unipMeasure K n r) := by
  obtain ⟨C, hC, hDC⟩ := exists_isCompact_superset_unipFundamentalDomain (K := K) (n := n) (r := r)
  have hc : Continuous fun X : UPos n r → 𝔸[K] => φ (unipGL X * g) :=
    hφ.comp (continuous_unipGL.mul continuous_const)
  exact (hc.continuousOn.integrableOn_compact hC).mono_set hDC
theorem constantTerm_add {φ ψ : AdelicGLn.AdelicGL K n → ℂ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (g : AdelicGLn.AdelicGL K n) :
    constantTerm r (φ + ψ) g = constantTerm r φ g + constantTerm r ψ g :=
  integral_add (integrableOn_constantTerm hφ g) (integrableOn_constantTerm hψ g)
theorem constantTerm_smul (c : ℂ) (φ : AdelicGLn.AdelicGL K n → ℂ) (g : AdelicGLn.AdelicGL K n) :
    constantTerm r (c • φ) g = c • constantTerm r φ g :=
  integral_smul c _
theorem constantTerm_zero (g : AdelicGLn.AdelicGL K n) :
    constantTerm r (0 : AdelicGLn.AdelicGL K n → ℂ) g = 0 := by
  simp [constantTerm]
def IsCuspidal (φ : AdelicGLn.AdelicGL K n → ℂ) : Prop :=
  ∀ r : ℕ, 0 < r → r < n → ∀ g, constantTerm r φ g = 0
variable (K n) in

def cuspForms : Submodule ℂ (AdelicGLn.AdelicGL K n → ℂ) where
  carrier := {φ | IsAutomorphicForm φ ∧ IsCuspidal φ}
  zero_mem' := ⟨isAutomorphicForm_zero, fun r _ _ g => constantTerm_zero g⟩
  add_mem' {φ ψ} hφ hψ := ⟨hφ.1.add hψ.1, fun r hr hrn g => by
    rw [constantTerm_add hφ.1.continuous hψ.1.continuous, hφ.2 r hr hrn g, hψ.2 r hr hrn g,
      add_zero]⟩
  smul_mem' c φ hφ := ⟨hφ.1.smul c, fun r hr hrn g => by
    rw [constantTerm_smul, hφ.2 r hr hrn g, smul_zero]⟩
end AutomorphicForm
end
end GroundTheory.Automorphic


