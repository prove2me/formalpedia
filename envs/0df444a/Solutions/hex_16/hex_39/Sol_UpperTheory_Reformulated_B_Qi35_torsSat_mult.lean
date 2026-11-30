-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qi35.torsSat_mult
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:08:19.005287+00:00
-- url     : https://prove2.me/submissions/6782ed77-f80c-48d6-8367-87d44d4c8837

import Definitions.hex_0e.hex_4b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TorsSatMult
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem _root_.solution :
    ∀ {M : Type} [inst : AddCommGroup M] (L : Set M)
    (N : Submodule ℤ M),
    (∀ x ∈ L, ∃ (n : ℤ), n ≠ (0 : ℤ) ∧ n • x ∈ N) → ∀ x ∈ Submodule.span ℤ L, ∃ (n : ℤ), n ≠ (0 : ℤ) ∧ n • x ∈ N  := by
  intro M _ L N h x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [smul_add]
    refine N.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact N.smul_mem b hx
    · rw [mul_smul]; exact N.smul_mem a hy
  | smul c x _ hx =>
    obtain ⟨a, ha, hx⟩ := hx
    refine ⟨a, ha, ?_⟩
    rw [smul_comm]; exact N.smul_mem c hx
