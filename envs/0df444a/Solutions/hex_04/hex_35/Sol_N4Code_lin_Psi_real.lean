-- Prove2me | solution 1 for N4Code.lin_Psi_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:19:12.2+00:00
-- url     : https://prove2.me/submissions/9d8def10-7347-4b0e-a16c-7cda55a52ebb

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d) :
    (∑ i ∈ Finset.Icc 1 d, ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) =
      linPsi C t d := by
  have hre : (∑ i ∈ Finset.Icc 1 d, (linAlpha5 C t (i - 1) : ℝ)) =
      ∑ j ∈ Finset.Icc 0 (d - 1), (linAlpha5 C t j : ℝ) := by
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp [Finset.mem_Icc] at hi ⊢
      omega
    · intro a ha b hb hab
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      omega
    · intro j hj
      refine ⟨j + 1, ?_, ?_⟩
      · have hj1 : j ≤ d - 1 := (Finset.mem_Icc.mp hj).2
        have hdsub : d - 1 + 1 = d := Nat.sub_add_cancel hd
        have hle' : j + 1 ≤ d - 1 + 1 := Nat.succ_le_succ hj1
        have hle : j + 1 ≤ d := by rwa [hdsub] at hle'
        simp [Finset.mem_Icc, hle]
      · have hsub : (j + 1) - 1 = j := by omega
        rw [hsub]
    · intro i hi
      rfl
  unfold linPsi
  rw [Int.cast_sub, Int.cast_sum, Int.cast_sum]
  rw [Finset.sum_sub_distrib, hre]
  norm_num
end N4Code
