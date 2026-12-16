-- Prove2me | solution 1 for DenserPlanarSC.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:57:01.252949+00:00
-- url     : https://prove2.me/submissions/12ae36ea-a7f0-40a8-a284-56fb7144558d

import Mathlib
import Definitions.hex_37.hex_f2.Def_DenserPlanarSC_PhaseGradient

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators
open DenserPlanarSC

private lemma shifted (b : ℕ) (j x : Fin (2^b)) :
    fourierState b j = kickPhase b x * fourierState b (j+x) := by
  unfold fourierState kickPhase
  rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 1
  rw [Fin.val_add_eq_ite]
  split
  · next h =>
    rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have he : ∀ z : ℂ, Complex.exp (z + 2 * Real.pi * Complex.I) = Complex.exp z := by
      intro z
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    conv_lhs => rw [← he]
    congr 1
    field_simp
    ring
  · rw [Nat.cast_add]
    congr 1
    ring

theorem solution (b : ℕ) (_hb : 0 < b)
    (A : Matrix (Fin (2 ^ b) × Fin (2 ^ b)) (Fin (2 ^ b) × Fin (2 ^ b)) ℂ) (hA : IsAdder b A)
    (x : Fin (2 ^ b)) :
    A *ᵥ addrTimesF b x =
        (fun yk : Fin (2 ^ b) × Fin (2 ^ b) =>
          (if yk.1 = x then 1 else 0) *
            ∑ j : Fin (2 ^ b), fourierState b j * (if yk.2 = j + x then 1 else 0)) ∧
      A *ᵥ addrTimesF b x = kickPhase b x • addrTimesF b x := by
  have column (y k j : Fin (2^b)) :
      A (y,k) (x,j) = if (y,k) = (x,j+x) then 1 else 0 := by
    have h := hA x j
    rw [Matrix.mulVec_single_one] at h
    simpa only [Matrix.col_apply, Pi.single_apply] using congrFun h (y,k)
  have action : A *ᵥ addrTimesF b x =
      (fun yk : Fin (2^b) × Fin (2^b) =>
        (if yk.1 = x then 1 else 0) *
          ∑ j : Fin (2^b), fourierState b j * (if yk.2 = j+x then 1 else 0)) := by
    funext ⟨y,k⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_eq_single x]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hy : y = x <;> by_cases hk : k = j+x <;>
        simp [addrTimesF, column, hy, hk]
    · intro a ha
      simp [addrTimesF,ha]
  refine ⟨action, ?_⟩
  rw [action]
  funext ⟨y,k⟩
  change (if y = x then 1 else 0) *
    (∑ j : Fin (2^b), fourierState b j * (if k = j+x then 1 else 0)) =
    kickPhase b x * ((if y = x then 1 else 0) * fourierState b k)
  rw [Fintype.sum_eq_single (k-x)]
  · rw [if_pos (sub_add_cancel k x).symm, mul_one, shifted b (k-x) x, sub_add_cancel]
    ring
  · intro j hj
    rw [if_neg (show k ≠ j+x from fun h => hj (eq_sub_iff_add_eq.mpr h.symm)), mul_zero]
