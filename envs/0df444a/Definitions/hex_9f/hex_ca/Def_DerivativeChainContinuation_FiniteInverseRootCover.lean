-- Prove2me | Definitions.hex_9f.hex_ca.Def_DerivativeChainContinuation_FiniteInverseRootCover
-- name    : DerivativeChainContinuation_FiniteInverseRootCover
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:50:22.781083+00:00
-- url     : https://prove2.me/theorems/9fca3100-2e77-4972-8fa3-360db114ab6a
-- title:
--   Finite root coverage and separation facts for inverse branches
-- statement:
--   The root-cover fact uses a nonzero polynomial, its degree bound, and the specified distinct roots. The separation fact retains the displayed gap and approximation-error hypotheses. These facts are used by the branch-function definitions.
--
--   Formalization Note. The exact statement types used inside the definition bundle are:
--
--   ```lean
--   DerivativeChainContinuation.certified_roots_distinct : ∀ (p q x y : ℂ) (e δ : ℝ), 2 * e < δ → δ ≤ ‖p - q‖ → ‖x - p‖ ≤ e → ‖y - q‖ ≤ e → x ≠ y
--   ```
--   ```lean
--   DerivativeChainContinuation.finite_polynomial_roots_cover : ∀ (d : ℕ) (p : Polynomial ℂ),
--     p ≠ 0 →
--       p.natDegree ≤ d →
--         ∀ (w : Fin d → ℂ),
--           Function.Injective w →
--             (∀ (i : Fin d), Polynomial.eval (w i) p = 0) → ∀ (v : ℂ), Polynomial.eval v p = 0 → ∃ i, v = w i
--   ```
-- source:
--   https://github.com/Amal-David/derivative-chain-prize/blob/21d2a2ac5cd4b4e6263cbc715dd5f925427fc976/continuation_formal/Source/FiniteInverseRootCover.lean#L26-L33; https://github.com/Amal-David/derivative-chain-prize/blob/21d2a2ac5cd4b4e6263cbc715dd5f925427fc976/continuation_formal/Source/FiniteInverseRootCover.lean#L6-L24

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial

theorem finite_polynomial_roots_cover (d : ℕ) (p : Polynomial ℂ)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d)
    (w : Fin d → ℂ) (hw : Function.Injective w) (hroots : ∀ i,p.eval (w i)=0)
    (v : ℂ) (hv : p.eval v=0) : ∃ i,v=w i := by
  classical
  let S := Finset.univ.image w
  have hs : S.card=d := by simp [S,Finset.card_image_of_injective _ hw]
  have he : p.roots=S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hroots i
    · omega
    · exact hp
  have hm := (mem_roots hp).mpr hv
  rw [he] at hm
  change v ∈ Finset.univ.image w at hm
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
  exact ⟨i,hi.symm⟩

theorem certified_roots_distinct (p q x y : ℂ) (e δ : ℝ)
    (hgap : 2*e < δ) (hpq : δ ≤ ‖p-q‖)
    (hx : ‖x-p‖ ≤ e) (hy : ‖y-q‖ ≤ e) : x ≠ y := by
  intro h
  have hnorm := norm_add_le (p-x) (y-q)
  have hsub : (p-x)+(y-q)=p-q := by rw [h]; ring
  rw [hsub,norm_sub_rev p x] at hnorm
  linarith
end DerivativeChainContinuation


