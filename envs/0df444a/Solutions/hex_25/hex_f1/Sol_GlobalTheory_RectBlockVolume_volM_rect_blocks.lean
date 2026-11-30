-- Prove2me | solution 1 for GlobalTheory.RectBlockVolume.volM_rect_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:59:23.531937+00:00
-- url     : https://prove2.me/submissions/54a1afd3-7407-4519-906b-4df2bfbba7d0

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_03.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProd
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBox
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMeasureTopBlockIntegralGLMaxIdeal
import Theorems.hex_c0.hex_3e.Thm_GlobalTheory_RectBlockVolume_rectEquiv_mp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.IndefR.Datum
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RectBlockVolume
variable {k : Type} [MeasurableSpace k] (ν : Measure k) [SigmaFinite ν]
namespace GlobalTheory.RectBlockVolume
theorem _root_.solution (A D B C : Type) [Fintype A] [Fintype D] [Fintype B] [Fintype C]
    (S₁₁ : Set (Matrix A B k)) (S₁₂ : Set (Matrix A C k)) (S₂₁ : Set (Matrix D B k)) (S₂₂ : Set (Matrix D C k)) :
    GlobalTheory.SplitWeil.volM ν (A ⊕ D) (B ⊕ C)
                 {x | x.toBlocks₁₁ ∈ S₁₁ ∧ x.toBlocks₁₂ ∈ S₁₂ ∧ x.toBlocks₂₁ ∈ S₂₁ ∧ x.toBlocks₂₂ ∈ S₂₂} =
      GlobalTheory.SplitWeil.volM ν A B S₁₁ * GlobalTheory.SplitWeil.volM ν A C S₁₂ * GlobalTheory.SplitWeil.volM ν D B S₂₁ *
        GlobalTheory.SplitWeil.volM ν D C S₂₂ := by
  haveI hσ : ∀ (m n : Type) [Fintype m] [Fintype n], SigmaFinite (GlobalTheory.SplitWeil.volM ν m n) := fun m n _ _ => by
    exact (inferInstance : SigmaFinite (Measure.pi fun _ : m => Measure.pi fun _ : n => ν :
      Measure (m → n → k)))
  haveI := hσ A B; haveI := hσ A C; haveI := hσ D B; haveI := hσ D C
  have hset : {x : Matrix (A ⊕ D) (B ⊕ C) k | x.toBlocks₁₁ ∈ S₁₁ ∧ x.toBlocks₁₂ ∈ S₁₂ ∧
      x.toBlocks₂₁ ∈ S₂₁ ∧ x.toBlocks₂₂ ∈ S₂₂} =
      rectEquiv (k := k) A D B C ⁻¹' ((S₁₁ ×ˢ S₁₂) ×ˢ (S₂₁ ×ˢ S₂₂)) := by
    ext x
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  rw [hset]
  refine ((rectEquiv_mp ν A D B C).measure_preimage_equiv ((S₁₁ ×ˢ S₁₂) ×ˢ (S₂₁ ×ˢ S₂₂))).trans ?_
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  ring
end GlobalTheory.RectBlockVolume
