-- Prove2me | solution 1 for SmithLCM.fin_sum_eq_divisors_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:22.065163+00:00
-- url     : https://prove2.me/submissions/521e3e2d-636a-4108-8197-ce8913915cb7

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (N m : ℕ) (g : ℕ → R) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (∑ x : Fin N, if (x : ℕ) + 1 ∣ m then g ((x : ℕ) + 1) else 0)
      = ∑ d ∈ Nat.divisors m, g d := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if x + 1 ∣ m then g (x + 1) else 0)]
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
      refine ⟨by omega, ?_⟩
      have heq1 : i = d - 1 := hd.symm
      rw [heq1]
      have heq2 : d - 1 + 1 = d := by omega
      rw [heq2]; exact hdvd
  rw [hset, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hde : d - 1 + 1 = d := by omega
    rw [hde]
  · intro a ha b hb hab
    simp only at hab
    have hapos : 1 ≤ a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 (by omega)
    have hbpos : 1 ≤ b := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 (by omega)
    omega
end SmithLCM
