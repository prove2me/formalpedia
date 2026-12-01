-- Prove2me | solution 1 for Smith.fin_sum_eq_divisors_sum_phi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:45.765822+00:00
-- url     : https://prove2.me/submissions/2f273167-33d6-4204-aab7-479faff08109

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant

set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (∑ x : Fin N, if (x : ℕ) + 1 ∣ m then (Nat.totient ((x : ℕ) + 1) : ℤ) else 0)
      = ∑ d ∈ Nat.divisors m, (Nat.totient d : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if x + 1 ∣ m then (Nat.totient (x + 1) : ℤ) else 0)]
  rw [← Finset.sum_filter]
  have hset : (Finset.range N).filter (fun i => i + 1 ∣ m) = (Nat.divisors m).image (· - 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hiN, hdvd⟩
      refine ⟨i + 1, ⟨hdvd, by omega⟩, by omega⟩
    · rintro ⟨d, ⟨hdvd, hmne⟩, hd⟩
      have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdvd
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      constructor
      · omega
      · have heq1 : i = d - 1 := hd.symm
        rw [heq1]
        have heq2 : d - 1 + 1 = d := by omega
        rw [heq2]; exact hdvd
  rw [hset, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hmpos : 0 < m := by omega
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hmpos
    have hde : d - 1 + 1 = d := by omega
    rw [hde]
  · intro a ha b hb hab
    simp only at hab
    have hapos : 1 ≤ a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 (by omega)
    have hbpos : 1 ≤ b := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 (by omega)
    omega
end Smith
