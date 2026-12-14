-- Prove2me | solution 1 for FourCubes.Minimum.missing_slot_forces_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:17:42.800374+00:00
-- url     : https://prove2.me/submissions/2ddbe840-cc72-4209-99ee-73cb8b619d95

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial





/-- A missing e-slot forces the corresponding linear coefficient to vanish.
Evaluate the cleared numerator at eᵢ=0, all other e's equal to one,
yᵢ=1, and all Z's equal to zero. -/
theorem _root_.solution {K : Type*} [Field K]
    (zCoeff : Fin 3 → K) (bCoeff : Fin 6 → K)
    (weight : Fin 6 → ℕ) (i : Fin 6) (hi : weight i = 0)
    (hregular : (X (.inl i) : MvPolynomial TestVariable K) ∣
      (∏ j : Fin 6, X (.inl j) ^ weight j) * linearNumerator zCoeff bCoeff) :
    bCoeff i = 0 := by
  let point : TestVariable → K := Sum.elim
    (fun j => if j = i then 0 else 1)
    (Sum.elim (fun j => if j = i then 1 else 0) (fun _ => 0))
  have hp : eval point (X (.inl i) : MvPolynomial TestVariable K) = 0 := by
    simp [point]
  have hw : eval point (∏ j : Fin 6, (X (.inl j) : MvPolynomial TestVariable K) ^ weight j) = 1 := by
    rw [map_prod]
    apply Finset.prod_eq_one
    intro j _
    by_cases hj : j = i
    · subst j
      simp [point, hi]
    · simp [point, hj]
  have hnum : eval point (linearNumerator zCoeff bCoeff) = bCoeff i := by
    rw [linearNumerator, map_add, map_mul, map_sum, map_sum]
    simp only [map_mul, eval_C, eval_X]
    have hz : (∑ k : Fin 3, zCoeff k * point (.inr (.inr k))) = 0 := by simp [point]
    rw [hz, mul_zero, zero_add, Finset.sum_eq_single i]
    · rw [map_prod]
      have he : (∏ k ∈ Finset.univ.erase i, eval point (X (.inl k))) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        simp [point, (Finset.mem_erase.mp hk).1]
      simp [point]
    · intro j _ hj
      simp [point, hj]
    · simp
  obtain ⟨q, hq⟩ := hregular
  have h := congrArg (eval point) hq
  simpa only [map_mul, hw, hnum, hp, one_mul, zero_mul] using h

























































end FourCubes.Minimum

end
