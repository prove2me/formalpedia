-- Prove2me | solution 1 for Gaps246.prime_kernel_error
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:42:33.262462+00:00
-- url     : https://prove2.me/submissions/e395c14f-d87a-4f9e-9dad-e4b998a301d8

import Mathlib
import Definitions.hex_44.hex_f3.Def_PG246_PrimeKernel
import Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open Filter
open scoped Topology PrimeGaps
set_option maxHeartbeats 2400000 in
theorem solution {k : ℕ} (m : Fin k) (p : ℝ) (hp : 2 ≤ p) (x y : Option (Fin k)) :
    |primeKernel m p x y -
      (if stripM m x = stripM m y then
        if stripM m x = none then 1 / (localPhi p x * localPhi p y) else 1 / (p-1)
       else 0)| ≤ 3 / (p-1)^2 := by
  have h : 0 < p-1 := by linarith
  have hh : 0 ≤ (p-2)^2 := sq_nonneg _
  rw [abs_le]
  cases x <;> cases y <;> simp only [primeKernel,stripM,localPhi,Option.some.injEq,
     reduceCtorEq,if_true,if_false]
  all_goals try split_ifs
  all_goals simp only [rawKernel,Option.some.injEq,reduceCtorEq,if_true,if_false]
  all_goals try split_ifs
  all_goals try simp only [Option.some.injEq,reduceCtorEq] at *
  all_goals try subst_vars
  all_goals try contradiction
  all_goals constructor <;> field_simp <;> nlinarith
