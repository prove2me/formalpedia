-- Prove2me | Definitions.hex_31.hex_f4.Def_SscCoverCharge
-- name    : SscCoverCharge
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:36:53.129241+00:00
-- url     : https://prove2.me/theorems/31f4123e-20c1-53ee-8183-a777793506bb
-- title:
--   Maximum cost in the actual Set Cover stream
-- statement:
--   Define the largest contraction charge over all sparse restrictions and all guesses, including instances with no feasible cover.

import Definitions.hex_c1.hex_1a.Def_SscCoverOptimum

namespace Ssc.CoverCharge

open CoverParameters

variable {n m : ℕ} (sets : Fin m→Finset (Fin n))
noncomputable def exponent (c : ℕ) (C : Finset (Fin m)) (j : ℕ) :=
  (c:ℝ)*cspExponent (CoverNative.chosenInput (CoverRestrict.restricted sets C) (groupsPos n)
    (CoverMinimum.cursor n (groups n) j)).s
noncomputable def peak (c k : ℕ) :=
  max 1 ((CoverOptimum.parts sets k).toFinset.sup (fun C=>(Finset.range (2^CoverGuess.width n (groups n))).sup (fun j=>2^⌈exponent sets c C j⌉₊)))
theorem positive (c k : ℕ) : 0<peak sets c k := Nat.zero_lt_one.trans_le (le_max_left ..)

theorem includes (c k : ℕ) (C : Finset (Fin m)) (h : C∈CoverOptimum.parts sets k) (j : ℕ) (v : j<2^CoverGuess.width n (groups n)) :
    2^⌈exponent sets c C j⌉₊≤peak sets c k :=
  ((Finset.le_sup (f:=fun j=>2^⌈exponent sets c C j⌉₊) (Finset.mem_range.mpr v)).trans
    (Finset.le_sup (f:=fun C=>(Finset.range (2^CoverGuess.width n (groups n))).sup (fun j=>2^⌈exponent sets c C j⌉₊)) (List.mem_toFinset.mpr h))).trans (le_max_right ..)

theorem uniform (c k : ℕ) (v : ℝ)
    (upper : ∀C∈CoverOptimum.parts sets k,∀j<2^CoverGuess.width n (groups n),exponent sets c C j≤v) :
    peak sets c k≤2^⌈v⌉₊ := by
  apply max_le (Nat.two_pow_pos _)
  apply Finset.sup_le
  intro C hC
  apply Finset.sup_le
  intro j hj
  exact Nat.pow_le_pow_right (by decide) (Nat.ceil_le_ceil (upper C (List.mem_toFinset.mp hC) j (Finset.mem_range.mp hj)))

end Ssc.CoverCharge


