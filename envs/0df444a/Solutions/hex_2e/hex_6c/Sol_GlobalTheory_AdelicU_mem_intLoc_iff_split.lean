-- Prove2me | solution 1 for GlobalTheory.AdelicU.mem_intLoc_iff_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:56:20.388134+00:00
-- url     : https://prove2.me/submissions/b9959297-a48c-4f0d-95c7-a16a5a256df8

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Theorems.hex_7a.hex_13.Thm_GlobalTheory_AdelicU_eq_or_eq_comp_conj
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_20.hex_81.Thm_GlobalTheory_AdelicU_mem_intLoc_iff_absFin_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.AdelicU
theorem _root_.solution (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) {y : Fv F v ⊗[F] E} :
    y ∈ intLoc F E v ↔
      splitProj τ y ∈ v.adicCompletionIntegers F ∧ splitProj (τ.comp σ) y ∈ v.adicCompletionIntegers F := by
  refine ⟨fun hy => ⟨splitProj_mem _ hy, splitProj_mem _ hy⟩, fun hy => ?_⟩
  refine mem_intLoc_iff_absFin_le_one.2 ((absFin_le_iff F v).2 fun ρ => ?_)
  rcases eq_or_eq_comp_conj h ((IsScalarTower.toAlgHom F (Fv F v) (FvBar F v)).comp τ) ρ with rfl | rfl
  · rw [finEmb_ofId_comp, absBar_algebraMap, nnnorm_le_one_iff_mem]; exact hy.1
  · rw [AlgHom.comp_assoc, finEmb_ofId_comp, absBar_algebraMap, nnnorm_le_one_iff_mem]; exact hy.2
end GlobalTheory.AdelicU
