-- Prove2me | solution 1 for HuKim2026AlternatingSum.avgInv_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:03:29.673772+00:00
-- url     : https://prove2.me/submissions/1d215865-3809-4a16-a42d-00ef7b0d9351

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

open HuKim2026AlternatingSum Polynomial Finset Filter Topology

noncomputable def deltaZ (p : ℤ[X]) : ℤ[X] := p.comp (X + 1) - p

lemma map_deltaZ (p : ℤ[X]) : (deltaZ p).map (Int.castRingHom ℚ) = delta (p.map (Int.castRingHom ℚ)) := by
  simp [deltaZ, delta, shift, Polynomial.map_comp, Polynomial.map_sub]

lemma map_deltaZ_iter (k : ℕ) (p : ℤ[X]) :
    (deltaZ^[k] p).map (Int.castRingHom ℚ) = delta^[k] (p.map (Int.castRingHom ℚ)) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← map_deltaZ, ih]

theorem solution (f0 : ℤ[X]) :
    ∃ (s : ℕ) (G : ℤ[X]),
      G.map (Int.castRingHom ℚ) = C ((2 : ℚ) ^ s) * avgInv (f0.map (Int.castRingHom ℚ)) := by
  set n := f0.natDegree with hn
  refine ⟨n, ∑ k ∈ Finset.range (n + 1), C ((-1 : ℤ) ^ k * 2 ^ (n - k)) * deltaZ^[k] f0, ?_⟩
  have hdeg : (f0.map (Int.castRingHom ℚ)).natDegree = n :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f0
  unfold avgInv
  rw [hdeg, Polynomial.map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.map_mul, map_deltaZ_iter, Polynomial.map_C, ← mul_assoc, ← C_mul]
  congr 2
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  have : (2:ℚ) ^ n = 2 ^ (n - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  have h2 : (-1 / 2 : ℚ) ^ k = (-1) ^ k * (2 ^ k)⁻¹ := by
    rw [show (-1 / 2 : ℚ) = (-1) * 2⁻¹ by ring, mul_pow, inv_pow]
  rw [this, h2]
  field_simp
