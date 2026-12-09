-- Prove2me | solution 1 for CartesianChebyshevSNFCore.chebU_ge_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:34:34.729626+00:00
-- url     : https://prove2.me/submissions/c6c8a4aa-3999-4666-baf1-bccc9ae70651

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (k d : Nat) : ((k + 1 : Nat) : Int) <= chebU k ((d + 2 : Nat) : Int) := by
  have hmono : ∀ n : Nat,
      ∃ a b : Nat,
        chebU n ((d + 2 : Nat) : Int) = (a : Int) ∧
        chebU (n + 1) ((d + 2 : Nat) : Int) = (b : Int) ∧
        n + 1 <= a ∧ a + 1 <= b := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, d + 2, rfl, rfl, Nat.le_refl 1, by omega⟩
    | succ j ih =>
      rcases ih with ⟨a, b, ha, hb, hge, hinc⟩
      have h2b : 2 * b <= (d + 2) * b := by
        have hle : 2 <= d + 2 := by omega
        exact Nat.mul_le_mul_right b hle
      have hab : a <= (d + 2) * b := by omega
      refine ⟨b, (d + 2) * b - a, hb, ?_, by omega, by omega⟩
      change ((d + 2 : Nat) : Int) * chebU (j + 1) ((d + 2 : Nat) : Int) -
          chebU j ((d + 2 : Nat) : Int) = (((d + 2) * b - a : Nat) : Int)
      rw [ha, hb, ← Int.natCast_mul, Int.ofNat_sub hab]
  rcases hmono k with ⟨a, _, ha, _, hge, _⟩
  rw [ha]
  exact Int.ofNat_le.mpr hge
