-- Prove2me | solution 1 for SharpQCap.claim_S3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:43.984984+00:00
-- url     : https://prove2.me/submissions/43e3be07-928d-403e-831c-5ac24f70d9b1

import Mathlib
import Definitions.hex_4c.hex_de.Def_SharpQCap_Boolean

open SharpQCap

private def flipBit {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j = i then !(x i) else x j

private lemma flip_sign {n : ℕ} (e x : Fin n → Bool) (i : Fin n) (hi : e i = true) :
    (-1 : ℝ) ^ dotBool e (flipBit i x) = -((-1 : ℝ) ^ dotBool e x) := by
  let a (y : Fin n → Bool) (j : Fin n) : ℕ := if e j = true ∧ y j = true then 1 else 0
  have split_dot (y : Fin n → Bool) :
      dotBool e y = (∑ j ∈ Finset.univ.erase i, a y j) + a y i := by
    rw [dotBool, Finset.card_filter]
    exact (Finset.sum_erase_add _ (a y) (Finset.mem_univ i)).symm
  have rest : (∑ j ∈ Finset.univ.erase i, a (flipBit i x) j) =
      ∑ j ∈ Finset.univ.erase i, a x j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [a, flipBit, (Finset.mem_erase.mp hj).1]
  rw [split_dot, split_dot, rest]
  cases hx : x i <;> simp [a, flipBit, hi, hx, pow_succ]

theorem solution (n t : ℕ) (q : (Fin n → Bool) → ℝ) (hq : IsMultilinearDegLE q t)
    (e : Fin n → Bool) (he : t < weight e) : hadamard q e = 0 := by
  obtain ⟨c, hc, hq⟩ := hq
  unfold hadamard
  apply mul_eq_zero_of_right
  simp_rw [hq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : c T = 0
  · simp [hT]
  have hcard : T.card ≤ t := by exact_mod_cast hc T hT
  unfold weight at he
  obtain ⟨i, hi, hiT⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard.trans_lt he)
  refine Finset.sum_ninvolution (flipBit i) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · intro x
    have hm : monomial T (flipBit i x) = monomial T x := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hiT (h ▸ hj)
      simp [flipBit, hji]
    rw [hm, flip_sign e x i (Finset.mem_filter.mp hi).2, mul_neg, add_neg_cancel]
  · intro x _ h
    have h' := congrFun h i
    cases hx : x i <;> simp [flipBit, hx] at h'
  · intro x
    funext j
    by_cases h : j = i <;> simp [flipBit, h]
