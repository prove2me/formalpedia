-- Prove2me | solution 1 for BeyondKappaQLS.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T07:37:34.916654+00:00
-- url     : https://prove2.me/submissions/108e1fde-9fae-4612-abc6-3886384c1523

import Mathlib
import Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query
import Theorems.hex_a2.hex_ad.Thm_BeyondKappaQLS_corollary_4

set_option autoImplicit false

open Matrix

namespace BeyondKappaQLS

theorem _root_.solution (U : Solver (ℝ × ℝ)) (hU : HasStrongTruncation U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ)
      (b : Fin N → ℂ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
      (Ob : Matrix (Fin N) (Fin N) ℂ), IsQLSInstance A b OA Ob →
      ∀ α ε : ℝ, 0 < ε → ε < 1 → effCond A b ε ≤ α →
        Succeeds (U N nA OA Ob (α, ε)).output (normalize (solution A b)) (C * ε) := by
  obtain ⟨C, hC, hU⟩ := hU
  refine ⟨C + 2, by linarith, ?_⟩
  intro N nA _ _ A b OA Ob hinst α ε hε0 hε1 hα
  obtain ⟨hp, herr⟩ := (hU N nA A b OA Ob hinst).2 α ε hε0 hε1 hα
  have htr := corollary_4 A hinst.1 hinst.2.1 b hinst.2.2.1 ε hε0 hε1 α hα
  refine ⟨hp, ?_⟩
  let v := normalize (U N nA OA Ob (α, ε)).output
  let y := normalize (svProjRight A (Set.Icc α⁻¹ 1) *ᵥ BeyondKappaQLS.solution A b)
  let x := normalize (BeyondKappaQLS.solution A b)
  change vnorm (v - x) ≤ _
  calc
    vnorm (v - x) ≤ vnorm (v - y) + vnorm (y - x) := by
      rw [show v - x = (v - y) + (y - x) by abel, vnorm, vnorm, vnorm]
      exact norm_add_le _ _
    _ ≤ C * ε + 2 * ε := add_le_add herr htr
    _ = (C + 2) * ε := by ring

end BeyondKappaQLS
