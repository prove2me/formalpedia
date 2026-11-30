-- Prove2me | solution 1 for GlobalTheory.AdelicU.exists_isProdMeasure_of_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:15.683838+00:00
-- url     : https://prove2.me/submissions/5d8248d5-c8ce-4484-9ad4-704fe4e30c4c

import Mathlib
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Theorems.hex_48.hex_bc.Thm_GlobalTheory_AdelicU_IsRestrProd_smul_inf
import Theorems.hex_c1.hex_6d.Thm_GlobalTheory_AdelicU_IsRestrGroup_exists_smul
import Theorems.hex_94.hex_86.Thm_GlobalTheory_AdelicU_isRestrGroup_GAd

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
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
variable [Submodule.IsLattice E L]
variable {σ J L}
variable (L)
namespace GlobalTheory.AdelicU
theorem _root_.solution (μ : Measure (GAd σ J)) [μ.IsHaarMeasure] :
    ∃ μi : ∀ w, Measure (GArch σ J w), IsProdMeasure σ J L μi (haarLoc σ J L) μ := by
  classical
  obtain ⟨c, hc, h⟩ := (isRestrGroup_GAd σ J L).exists_smul (μi := fun _ => Measure.haar) (μf := haarLoc σ J L)
    (fun _ => inferInstance) (fun _ => inferInstance) (.of_forall (haarLoc_stabLoc σ J L)) μ
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have := h.smul_inf w (inv_ne_zero hc)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  exact ⟨_, this⟩
end GlobalTheory.AdelicU
