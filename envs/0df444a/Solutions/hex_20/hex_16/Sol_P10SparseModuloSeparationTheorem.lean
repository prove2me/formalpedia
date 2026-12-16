-- Prove2me | solution 1 for P10SparseModuloSeparationTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T19:59:33.444755+00:00
-- url     : https://prove2.me/submissions/bc88de37-511d-48b9-a40d-540c95a02531

import Definitions.hex_9b.hex_9c.Def_P10SparseModuloSeparation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Combinatorics.Colex
import Mathlib.Tactic.Linarith

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 600000

open Finset

private theorem code_sum_image {n : ℕ} (S : SparseBDD.Term n) :
    SparseBDD.code S = ∑ i ∈ S.image Fin.val, 2^i := by
  rw [sum_image Fin.val_injective.injOn]
  rfl

private theorem code_injective {n : ℕ} :
    Function.Injective (SparseBDD.code (n := n)) := by
  intro A B h
  rw [code_sum_image, code_sum_image] at h
  exact image_injective Fin.val_injective
    (geomSum_injective (n := 2) le_rfl h)

private theorem code_small {n : ℕ} (S : SparseBDD.Term n) :
    SparseBDD.code S < 2^n := by
  rw [code_sum_image]
  apply Nat.geomSum_lt (by decide)
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  exact j.isLt

private theorem lcm_lower (b : ℕ) :
    2^b < (4 * (b + 1)).lcmUpto := by
  have est : 4 * (b + 1) + 1 < 2^(b + 3) := by
    induction b with
    | zero => decide
    | succ b ih =>
      rw [show b + 1 + 3 = (b + 3) + 1 by omega, pow_succ]
      omega
  by_contra! le
  have h := Chebyshev.two_pow_le_mul_lcmUpto (4 * (b + 1))
  have a := lt_of_le_of_lt (h.trans (Nat.mul_le_mul_left _ le))
    (Nat.mul_lt_mul_of_pos_right est (show 0 < 2^b by positivity))
  rw [← pow_add] at a
  exact (not_lt_of_ge
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) a

theorem solution : P10SparseModuloSeparation := by
  intro n k A hcard
  let pair := A ×ˢ A
  let delta : SparseBDD.Term n × SparseBDD.Term n → ℕ := fun z =>
    if SparseBDD.code z.1 < SparseBDD.code z.2 then
      SparseBDD.code z.2 - SparseBDD.code z.1 else 1
  have pos : 0 < ∏ z ∈ pair, delta z := by
    apply prod_pos
    intro z hz
    unfold delta
    split <;> omega
  have bound : (∏ z ∈ pair, delta z) ≤ 2^(n * (k * k)) := by
    calc
      _ ≤ ∏ _z ∈ pair, (2 : ℕ)^n := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro z hz
        have hs := code_small z.2
        unfold delta
        split <;> omega
      _ = 2^(n * (A.card * A.card)) := by
        rw [prod_const, ← pow_mul, card_product]
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul hcard hcard))
  by_contra! no
  have div : (SparseBDD.cap n k).lcmUpto ∣ ∏ z ∈ pair, delta z := by
    apply Finset.lcm_dvd
    intro p hp
    have bad := no p (mem_Icc.mp hp).1 (mem_Icc.mp hp).2
    unfold Set.InjOn at bad
    push Not at bad
    obtain ⟨a, ha, b, hb, eq, ne⟩ := bad
    have mod := (ZMod.natCast_eq_natCast_iff _ _ p).mp eq
    have unequal : SparseBDD.code a ≠ SparseBDD.code b :=
      fun e => ne (code_injective e)
    rcases lt_or_gt_of_ne unequal with lt | gt
    · apply dvd_trans _
        (dvd_prod_of_mem delta
          (show (a, b) ∈ pair from mem_product.mpr ⟨ha, hb⟩))
      simpa [delta, lt] using (Nat.modEq_iff_dvd' lt.le).mp mod
    · apply dvd_trans _
        (dvd_prod_of_mem delta
          (show (b, a) ∈ pair from mem_product.mpr ⟨hb, ha⟩))
      simpa [delta, gt] using (Nat.modEq_iff_dvd' gt.le).mp mod.symm
  exact not_lt_of_ge ((Nat.le_of_dvd pos div).trans bound) (lcm_lower _)

#print axioms solution
