-- Prove2me | solution 1 for GlobalTheory.sum_log_norm_embeddings_padicComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:05.209506+00:00
-- url     : https://prove2.me/submissions/031f3311-8ff6-4fc0-b44e-44256f2c98d9

import Mathlib
import Definitions.hex_7e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicProductFormula
import Theorems.hex_72.hex_de.Thm_GlobalTheory_norm_ratCast_padicComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (a : K) (ha : a ≠ 0) :
    ∑ᶠ j : K →+* ℂ_[p], Real.log ‖j a‖ = -((padicValRat p (Algebra.norm ℚ a) : ℝ) * Real.log p) := by
  classical
  have hN : Algebra.norm ℚ a ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  rw [finsum_eq_sum_of_fintype]
  have hsum : ∑ j : K →+* ℂ_[p], Real.log ‖j a‖ = ∑ σ : K →ₐ[ℚ] ℂ_[p], Real.log ‖σ a‖ := by
    refine Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ_[p]) _ _ (fun j => rfl)
  rw [hsum, ← Real.log_prod (fun σ _ => (norm_ne_zero_iff.2 ((map_ne_zero σ).2 ha))), ← norm_prod,
    ← Algebra.norm_eq_prod_embeddings ℚ ℂ_[p] a]
  have : (algebraMap ℚ ℂ_[p]) (Algebra.norm ℚ a) = ((Algebra.norm ℚ a : ℚ) : ℂ_[p]) := by simp
  rw [this, norm_ratCast_padicComplex, padicNorm.eq_zpow_of_nonzero hN]
  push_cast
  rw [Real.log_zpow]
  push_cast
  ring
end GlobalTheory
