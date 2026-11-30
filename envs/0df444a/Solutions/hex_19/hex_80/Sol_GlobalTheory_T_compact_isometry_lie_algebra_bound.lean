-- Prove2me | solution 1 for GlobalTheory.T.compact_isometry_lie_algebra_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:32:03.875458+00:00
-- url     : https://prove2.me/submissions/38ef01d3-7e73-433e-9a1f-b86a388cb9d6

import Mathlib
import Definitions.hex_12.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactIsometryLieAlgebraBound
import Mathlib
import Definitions.hex_71.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactIsometryLieAlgebraBoundStatement
import Theorems.hex_87.hex_06.Thm_GlobalTheory_LieIwasawa_decomp
import Theorems.hex_b0.hex_48.Thm_GlobalTheory_UniformLieDecomp_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (A R : Matrix (Fin n) (Fin n) ℂ) (ε : Fin n → Bool), Aᴴ = A →
    Rᴴ * A * R = Matrix.diagonal (fun i => if ε i then (1 : ℂ) else -1) →
    ∀ v : Fin n → ℂ, star v ⬝ᵥ A *ᵥ v = 0 →
    ∀ (T : Type) [TopologicalSpace T] (S : Set T), IsCompact S →
    ∀ m : T → Matrix (Fin n) (Fin n) ℂ, ContinuousOn m S → (∀ t ∈ S, (m t)ᴴ * A * m t = A) →
    ∀ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ * A + A * X = 0 →
      ∃ (e e' : ℕ) (Yb : Fin e → Matrix (Fin n) (Fin n) ℂ) (l : Fin e → ℂ) (Zb : Fin e' → Matrix (Fin n) (Fin n) ℂ) (C : ℝ),
        (∀ j, (Yb j)ᴴ * A + A * Yb j = 0 ∧ Yb j *ᵥ v = l j • v) ∧
        (∀ j, (Zb j)ᴴ * A + A * Zb j = 0 ∧ (R⁻¹ * Zb j * R)ᴴ = -(R⁻¹ * Zb j * R)) ∧
        ∀ t ∈ S, ∃ (c : Fin e → ℝ) (c' : Fin e' → ℝ), (∀ j, |c j| ≤ C) ∧ (∀ j, |c' j| ≤ C) ∧
          X = ∑ j, c j • ((m t)⁻¹ * Yb j * m t) + ∑ j, c' j • Zb j := by
  first | exact @GlobalTheory.UniformLieDecomp.decomp | exact GlobalTheory.UniformLieDecomp.decomp | (intros; apply GlobalTheory.UniformLieDecomp.decomp <;> assumption)
end _root_.GlobalTheory.T
