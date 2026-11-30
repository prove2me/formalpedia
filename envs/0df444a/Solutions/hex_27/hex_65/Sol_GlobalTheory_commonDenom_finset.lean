-- Prove2me | solution 1 for GlobalTheory.commonDenom_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:32:42.130955+00:00
-- url     : https://prove2.me/submissions/35005268-3896-4b73-8a3c-fbbf6419ff75

import Mathlib
import Definitions.hex_d0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementCoordinatePolynomials

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {k C : Type} [Field k] [Field C] [Algebra k C] {d : ℕ}
    (t : Fin d → C) (F : Finset C)
    (hF : ∀ y ∈ F, y ∈ IntermediateField.adjoin k (Set.range t)) :
    ∃ Δ : MvPolynomial (Fin d) k, MvPolynomial.aeval t Δ ≠ 0 ∧
      ∀ y ∈ F, ∃ r : MvPolynomial (Fin d) k, MvPolynomial.aeval t r = MvPolynomial.aeval t Δ * y := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert a F ha ih =>
    obtain ⟨Δ₀, hΔ₀, hF₀⟩ := ih (fun y hy => hF y (Finset.mem_insert_of_mem hy))
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k t a).1
      (hF a (Finset.mem_insert_self a F))
    by_cases hs : MvPolynomial.aeval t s = 0
    · refine ⟨Δ₀, hΔ₀, ?_⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · refine ⟨0, ?_⟩
        rw [hrs, hs, div_zero]; simp
      · exact hF₀ y hy
    · refine ⟨Δ₀ * s, by simp [hΔ₀, hs], ?_⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · refine ⟨Δ₀ * r, ?_⟩
        rw [hrs, map_mul, map_mul]
        field_simp
      · obtain ⟨r', hr'⟩ := hF₀ y hy
        refine ⟨r' * s, ?_⟩
        rw [map_mul, map_mul, hr']; ring
end GlobalTheory
