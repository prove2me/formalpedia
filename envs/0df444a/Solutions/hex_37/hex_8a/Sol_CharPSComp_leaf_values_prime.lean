-- Prove2me | solution 1 for CharPSComp.leaf_values_prime
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:39:23.707477+00:00
-- url     : https://prove2.me/submissions/12eb410c-a41d-4ab4-a174-d1739eb6bfa9

import Mathlib
import Definitions.hex_a0.hex_68.Def_CharPSComp_J

open Polynomial

namespace CharPSComp

theorem trunc_C {R : Type*} [CommRing R] (u : ℕ) (hu : 1 ≤ u) (a : R) :
    trunc u (C a) = C a := by
  ext k
  simp only [trunc, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, coeff_C]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; omega
  · simp [hk.ne']

theorem trunc_one {R : Type*} [CommRing R] (F : R[X]) : trunc 1 F = C (F.coeff 0) := by
  simp [trunc]

theorem Phi_coeff_zero {R : Type*} [CommRing R] (k : ℕ) (A : R[X]) :
    (Phi k A).coeff 0 = A.coeff 0 ^ k := by
  simp only [Phi, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp

end CharPSComp

open Polynomial CharPSComp in
theorem solution {R : Type*} [CommRing R] [Nontrivial R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (f g : R[X]) (hf : f.degree < m)
    (hg : g.degree < n) (t : ℕ) (ht : t < Kpow p m n) :
    J (Npow p n) m (Kpow p m n) t f g
      = C ((strided f m (Kpow p m n) t).eval (g.coeff 0 ^ Kpow p m n)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rcases le_or_gt m n with hmn | hmn
  · have hmin : min m n = m := min_eq_left hmn
    have hK : m ≤ Kpow p m n := by
      unfold Kpow; rw [hmin]; exact Nat.le_pow_clog hp m
    have hKN : Kpow p m n ≤ Npow p n := by
      unfold Kpow Npow
      exact Nat.pow_le_pow_right (by omega) (Nat.clog_mono_right p (min_le_right m n))
    have hKpos : 0 < Kpow p m n := by omega
    have hs : strided f m (Kpow p m n) t = C (if t < m then f.coeff t else 0) := by
      unfold strided
      rw [Finset.sum_eq_single 0]
      · split_ifs <;> simp_all
      · intro i _ hi
        have : Kpow p m n ≤ Kpow p m n * i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)
        rw [if_neg (by omega)]
      · intro h; simp at h; omega
    unfold J
    rw [hs, C_comp, eval_C]
    exact trunc_C _ ((Nat.one_le_div_iff hKpos).2 hKN) _
  · have hKN : Kpow p m n = Npow p n := by
      unfold Kpow Npow; rw [min_eq_right hmn.le]
    have hNpos : 0 < Npow p n := by unfold Npow; positivity
    unfold J gamma
    rw [hKN, Nat.div_self hNpos, trunc_one, trunc_one, Phi_coeff_zero, comp_C, coeff_C_zero]
