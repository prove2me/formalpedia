-- Prove2me | solution 1 for AHU.FFT.theorem_7_1
-- status  : ACCEPTED   (prove)
-- author  : @Zehao Jin
-- created : 2026-12-08T19:08:39.742887+00:00
-- url     : https://prove2.me/submissions/0effe46b-0282-4172-80e0-b9af62d357ee

import Mathlib
import Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot
import Definitions.hex_b6.hex_4d.Def_AHU_FFT_DFT
import Definitions.hex_4f.hex_2c.Def_AHU_FFT_Convolution

namespace AHUFFTTheorem71Aux

open AHU.FFT

variable {R : Type*} [CommRing R]

lemma entry_fin {n : ℕ} (a : Fin n → R) (i : Fin n) : entry a ((i : ℕ) : ℤ) = a i := by
  unfold entry
  rw [dif_pos ⟨by omega, by exact_mod_cast i.2⟩]
  congr 1

lemma entry_of_ge {n : ℕ} (a : Fin n → R) (i : ℕ) (h : n ≤ i) : entry a (i : ℤ) = 0 := by
  unfold entry
  rw [dif_neg (by omega)]

lemma dft_pad (ω : R) {n : ℕ} (a : Fin n → R) (k : Fin (2 * n)) :
    dft ω (pad a) k = ∑ i : Fin n, a i * ω ^ ((k : ℕ) * (i : ℕ)) := by
  set g : ℕ → R := fun i => entry a (i : ℤ) * ω ^ ((k : ℕ) * i) with hg
  have h1 : dft ω (pad a) k = ∑ i : Fin (2 * n), g i := rfl
  have h2 : ∑ i : Fin n, a i * ω ^ ((k : ℕ) * (i : ℕ)) = ∑ i : Fin n, g i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg, entry_fin]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
  intro i _ hi
  simp only [Finset.mem_range, not_lt] at hi
  simp only [hg, entry_of_ge a i hi, zero_mul]

lemma entry_sub_eq_sum {n : ℕ} (b : Fin n → R) (i l : ℕ) :
    entry b ((l : ℤ) - (i : ℤ)) = ∑ j : Fin n, if i + (j : ℕ) = l then b j else 0 := by
  unfold entry
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨((l : ℤ) - (i : ℤ)).toNat, by omega⟩]
    · rw [if_pos (by simp only; omega)]
    · intro j _ hj
      rw [if_neg]
      intro hij
      apply hj
      ext
      simp only
      omega
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro hij
    apply h
    have := j.2
    omega

theorem main (n : ℕ) (ω : R) (hω : IsPrincipalRoot ω (2 * n))
    (hn : IsUnit ((2 * n : ℕ) : R)) (a b : Fin n → R) :
    convolution a b = idft ω (dft ω (pad a) * dft ω (pad b)) := by
  obtain ⟨_, hωN, hsum⟩ := hω
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · funext l; exact l.elim0
  set N := 2 * n with hN
  have hNpos : 0 < N := by omega
  have hωu : IsUnit ω := by
    refine IsUnit.of_mul_eq_one (ω ^ (N - 1)) ?_
    rw [← pow_succ', Nat.sub_add_cancel hNpos, hωN]
  set ν := Ring.inverse ω with hνdef
  have hνω : ν * ω = 1 := Ring.inverse_mul_cancel ω hωu
  have hωNk : ∀ k : ℕ, ω ^ (k * N) = 1 := fun k => by rw [mul_comm, pow_mul, hωN, one_pow]
  -- the geometric sum
  have geo : ∀ i j l : ℕ, i < n → j < n → l < N →
      ∑ k : Fin N, ω ^ ((k : ℕ) * i) * ω ^ ((k : ℕ) * j) * ν ^ (l * (k : ℕ)) =
        if i + j = l then (N : R) else 0 := by
    intro i j l hi hj hl
    have hterm : ∀ k : ℕ, ω ^ (k * i) * ω ^ (k * j) * ν ^ (l * k) = ω ^ (k * (i + j + (N - l))) := by
      intro k
      have hν : ν ^ (l * k) = ω ^ (k * (N - l)) := by
        have e : k * N = l * k + k * (N - l) := by
          zify [hl.le]; ring
        calc ν ^ (l * k) = ν ^ (l * k) * ω ^ (k * N) := by rw [hωNk, mul_one]
          _ = (ν * ω) ^ (l * k) * ω ^ (k * (N - l)) := by
            rw [e, pow_add, mul_pow, mul_assoc]
          _ = ω ^ (k * (N - l)) := by rw [hνω, one_pow, one_mul]
      rw [hν, ← pow_add, ← pow_add, ← mul_add, ← mul_add]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => ω ^ (k * (i + j + (N - l)))) N]
    split_ifs with hij
    · have : i + j + (N - l) = N := by omega
      rw [this]
      simp [hωNk]
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hsum _ (by omega) (by omega)
      · have : i + j + (N - l) = N + (i + j - l) := by omega
        have hk : ∀ k : ℕ, ω ^ (k * (N + (i + j - l))) = ω ^ (k * (i + j - l)) := by
          intro k; rw [mul_add, pow_add, hωNk, one_mul]
        simp_rw [this, hk]
        exact hsum _ (by omega) (by omega)
  funext l
  simp only [idft, convolution, Pi.mul_apply, dft_pad]
  have hl := l.2
  have step1 : ∑ k : Fin N, (∑ i : Fin n, a i * ω ^ ((k : ℕ) * (i : ℕ))) *
        (∑ j : Fin n, b j * ω ^ ((k : ℕ) * (j : ℕ))) * ν ^ ((l : ℕ) * (k : ℕ)) =
      ∑ i : Fin n, ∑ j : Fin n, a i * b j *
        ∑ k : Fin N, ω ^ ((k : ℕ) * i) * ω ^ ((k : ℕ) * j) * ν ^ ((l : ℕ) * (k : ℕ)) := by
    simp_rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have step2 : ∑ i : Fin n, ∑ j : Fin n, a i * b j *
        ∑ k : Fin N, ω ^ ((k : ℕ) * i) * ω ^ ((k : ℕ) * j) * ν ^ ((l : ℕ) * (k : ℕ)) =
      (N : R) * ∑ i : Fin n, a i * ∑ j : Fin n, if (i : ℕ) + (j : ℕ) = l then b j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [geo i j l i.2 j.2 hl]
    split_ifs <;> ring
  rw [step1, step2, ← mul_assoc, Ring.inverse_mul_cancel _ hn, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_sub_eq_sum]

end AHUFFTTheorem71Aux

open AHU.FFT in
theorem solution {R : Type*} [CommRing R] (n : ℕ) (ω : R) (hω : IsPrincipalRoot ω (2 * n))
    (hn : IsUnit ((2 * n : ℕ) : R)) (a b : Fin n → R) :
    convolution a b = idft ω (dft ω (pad a) * dft ω (pad b)) :=
  AHUFFTTheorem71Aux.main n ω hω hn a b
