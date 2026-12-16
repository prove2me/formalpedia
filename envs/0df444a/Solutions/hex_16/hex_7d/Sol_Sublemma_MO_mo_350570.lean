-- Prove2me | solution 1 for Sublemma.MO.mo_350570
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:05.775159+00:00
-- url     : https://prove2.me/submissions/d17c667f-bb91-4065-8783-ae04d2295353

import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Definitions.hex_5e.hex_a1.Def_Sublemma_Defs_mo_350570

set_option autoImplicit false

open Sublemma.Defs.mo_350570
open Matrix
open Problem

open Matrix Filter Topology in

theorem solution : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (D : Matrix (Fin n) (Fin n) ℝ), D.IsSymm →
      ∀ xs : Fin n → ℝ, Feasible A b xs → (∀ x, Feasible A b x → Q c D xs ≤ Q c D x) →
        ∀ x, Feasible A b x → (c + xs ᵥ* D) ⬝ᵥ xs ≤ (c + xs ᵥ* D) ⬝ᵥ x := by
  intro m n A b c D hD xs hxs hmin x hx
  let g := c + xs ᵥ* D
  let d := x - xs
  let q := d ⬝ᵥ (D *ᵥ d)
  have key {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 ≤ g ⬝ᵥ d + t / 2 * q := by
    have := hmin (xs + t • d) ⟨fun i => ?_, fun j => ?_⟩
    rotate_left
    · simp [d, mulVec_add, mulVec_smul, mulVec_sub]
      nlinarith [hxs.1 i, hx.1 i]
    · simp [d]
      nlinarith [hxs.2 j, hx.2 j]
    have e : d ⬝ᵥ (D *ᵥ xs) = (xs ᵥ* D) ⬝ᵥ d := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hD.eq, dotProduct_mulVec]
    simp only [Q, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, e, ← dotProduct_mulVec xs D d] at this
    simp only [g, q, add_dotProduct, ← dotProduct_mulVec xs D d]
    nlinarith
  have := ge_of_tendsto (((by fun_prop : Continuous fun t : ℝ => g ⬝ᵥ d + t / 2 * q).tendsto' 0 _
    rfl).mono_left nhdsWithin_le_nhds) (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t h => key h.1 h.2)
  simp [d, dotProduct_sub] at this
  linarith
