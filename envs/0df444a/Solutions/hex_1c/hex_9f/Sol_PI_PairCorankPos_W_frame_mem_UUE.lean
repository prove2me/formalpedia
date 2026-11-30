-- Prove2me | solution 1 for PI.PairCorankPos.W.frame_mem_UUE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:08:55.810544+00:00
-- url     : https://prove2.me/submissions/6c5db271-03a4-4762-b308-b6db48695959

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_26.hex_9f.Def_Lemmata_GeneralBFactLeftAlt_Imports
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Theorems.hex_2e.hex_b8.Thm_PI_PairCorankPos_W_exists_smul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.PairCorankPos.W
theorem _root_.solution {S : HSpace E} {r : ℕ} {T T' : E} (Λ : Submodule (𝓞 E) S.V)
    (hΛ : Submodule.IsLattice E Λ) (F : LFlag S r T) (F' : LFlag S r T')
    (hL : IsLift Λ F) (hL' : IsLift Λ F') :
    ∀ s, Sum.elim F.fl.fvec F'.fl.fvec s ∈ UUE Λ F F' := by
  have hUU : ∀ x, x ∈ UU Λ F F' → x ∈ UUE Λ F F' := fun x hx => Submodule.subset_span hx
  have hA : XLam Λ F ≤ UU Λ F F' := by
    unfold UU; exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hB : Submodule.span (𝓞 E) {F.zt} ≤ UU Λ F F' := by
    unfold UU; exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  have hC : XLam Λ F' ≤ UU Λ F F' := by
    unfold UU; exact le_sup_right.trans le_sup_left
  have hD : Submodule.span (𝓞 E) {F'.zt} ≤ UU Λ F F' := by
    unfold UU; exact le_sup_right

  have hX : ∀ {T₀ : E} (G : LFlag S r T₀), XLam Λ G ≤ UU Λ F F' → ∀ j : Fin r,
      G.fl.e j ∈ UUE Λ F F' := by
    intro T₀ G hG j
    obtain ⟨c, hc, hcv⟩ := exists_smul_mem Λ hΛ (G.fl.e j)
    have hcX : c • G.fl.e j ∈ XLam Λ G := by
      refine Submodule.mem_inf.2 ⟨hcv, ?_⟩
      rw [Submodule.restrictScalars_mem, ← algebraMap_smul E c (G.fl.e j)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have h1 : c • G.fl.e j ∈ UUE Λ F F' := hUU _ (hG hcX)
    have hc' : algebraMap (𝓞 E) E c ≠ 0 := by
      intro h; apply hc
      exact (IsFractionRing.injective (𝓞 E) E) (by rw [h, map_zero])
    rw [← algebraMap_smul E c (G.fl.e j)] at h1
    have := Submodule.smul_mem (UUE Λ F F') (algebraMap (𝓞 E) E c)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hc', one_smul] at this
  rintro (i | i)
  · induction i using Fin.lastCases with
    | last =>
      show F.fl.fvec (Fin.last r) ∈ UUE Λ F F'
      rw [FlagG.fvec, Fin.snoc_last, ← hL.2]
      exact hUU _ (hB (Submodule.mem_span_singleton_self _))
    | cast j =>
      show F.fl.fvec (Fin.castSucc j) ∈ UUE Λ F F'
      rw [FlagG.fvec, Fin.snoc_castSucc]
      exact hX F hA j
  · induction i using Fin.lastCases with
    | last =>
      show F'.fl.fvec (Fin.last r) ∈ UUE Λ F F'
      rw [FlagG.fvec, Fin.snoc_last, ← hL'.2]
      exact hUU _ (hD (Submodule.mem_span_singleton_self _))
    | cast j =>
      show F'.fl.fvec (Fin.castSucc j) ∈ UUE Λ F F'
      rw [FlagG.fvec, Fin.snoc_castSucc]
      exact hX F' hC j
end PI.PairCorankPos.W
