-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.JacquetBridge.jacquetFiniteLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:21:57.338958+00:00
-- url     : https://prove2.me/submissions/f4477192-3bc2-45d9-b0fa-8ffef0b75f13

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Theorems.hex_da.hex_74.Thm_GlobalTheory_CompanionTheory_JacquetBridge_hasFiniteLength_jacU_of_labelling
import Theorems.hex_0a.hex_96.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_jacU_reindex
import Theorems.hex_5a.hex_27.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_twist_iff
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_SmGL_hasFiniteLength_comp_iff
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_a3.hex_cb.Thm_GroundTheory_Automorphic_Parabolic_hasFiniteLength_jacquetRep
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JacquetBlocks
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacquetBridge
namespace GlobalTheory.CompanionTheory.JacquetBridge
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], GlobalTheory.SmGL.JacquetFiniteLength k := by
  intro k _ _ _ _ α n m _ _ _ _ _ _ e V _ _ π hπ hfl
  show HasFiniteLength (GlobalTheory.SmGL.twist (jacU e π) (deltaHalf k m)⁻¹)
  rw [hasFiniteLength_twist_iff]
  let ψ : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let e0 : (Σ a, m a) ≃ Fin (Fintype.card n) := e.trans ψ.symm
  have he : e0.trans ψ = e := by
    ext x
    simp [e0]
  rw [← he]
  refine hasFiniteLength_jacU_reindex e0 ψ π ?_
  let o : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  let β : Fin (Fintype.card n) → ℕ := fun i => (o (blk e0 i) : ℕ)
  have hβ : ∀ i j, β i < β j ↔ blk e0 i < blk e0 j := fun i j => by
    show (o (blk e0 i) : ℕ) < (o (blk e0 j) : ℕ) ↔ _
    rw [← Fin.lt_def]
    exact o.lt_iff_lt
  refine hasFiniteLength_jacU_of_labelling e0 hβ _ ?_
  refine GroundTheory.Automorphic.Parabolic.hasFiniteLength_jacquetRep ?_ ?_ β
  · intro v
    have hcont : Continuous (Units.mapEquiv (Matrix.reindexAlgEquiv k k ψ).toMulEquiv) := by
      show Continuous (Units.map (Matrix.reindexAlgEquiv k k ψ).toMulEquiv.toMonoidHom)
      exact Units.continuous_map (continuous_id.matrix_reindex ψ ψ)
    have hset : (GroundTheory.Automorphic.stabilizerOf
        (π.comp (Units.mapEquiv (Matrix.reindexAlgEquiv k k ψ).toMulEquiv).toMonoidHom) v :
          Set (GL (Fin (Fintype.card n)) k)) =
        (Units.mapEquiv (Matrix.reindexAlgEquiv k k ψ).toMulEquiv) ⁻¹' {g | π g v = v} := by
      ext g
      exact GroundTheory.Automorphic.mem_stabilizerOf
    rw [hset]
    exact (hπ v).preimage hcont
  · exact (hasFiniteLength_comp_iff π _ (MulEquiv.surjective _)).2 hfl
end GlobalTheory.CompanionTheory.JacquetBridge
