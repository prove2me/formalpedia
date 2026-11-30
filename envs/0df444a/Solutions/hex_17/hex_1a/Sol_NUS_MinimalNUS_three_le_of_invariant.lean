-- Prove2me | solution 1 for NUS.MinimalNUS.three_le_of_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:27:46.49518+00:00
-- url     : https://prove2.me/submissions/92283d09-335b-4b89-a76c-e0c2298d2605

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}
namespace NUS.MinimalNUS
theorem _root_.solution (S : MinimalNUS p n) (P : S.Pairing) {X' Y' : Finset (Fin n)}
    (hX' : X'.Nonempty) (hY' : Y'.Nonempty)
    (hinv : ∀ t ∈ rectangle X' Y', P.μ t ∈ rectangle X' Y') :
    3 ≤ X'.card + Y'.card := by
  by_contra hlt
  have hx := Finset.card_pos.mpr hX'
  have hy := Finset.card_pos.mpr hY'
  have hx1 : X'.card = 1 := by omega
  have hy1 : Y'.card = 1 := by omega
  obtain ⟨i₀, hX0⟩ := Finset.card_eq_one.mp hx1
  obtain ⟨j₀, hY0⟩ := Finset.card_eq_one.mp hy1
  obtain ⟨i', hi', j', hj', hEq⟩ := hinv s(i₀, j₀) ⟨i₀, by simp [hX0], j₀, by simp [hY0], rfl⟩
  rw [hX0, Finset.mem_singleton] at hi'
  rw [hY0, Finset.mem_singleton] at hj'
  exact P.ne s(i₀, j₀) (by rw [hEq, hi', hj'])
end NUS.MinimalNUS
