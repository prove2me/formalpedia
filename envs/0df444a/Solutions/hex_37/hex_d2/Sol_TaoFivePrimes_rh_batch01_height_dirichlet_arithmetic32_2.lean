-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic32
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:54:09.939087+00:00
-- url     : https://prove2.me/submissions/c610f5fa-0211-4682-b770-449978ac8826

import Mathlib
import Definitions.hex_27.hex_6f.Def_TaoFivePrimes_RHBatch01DirichletArithmetic
import Definitions.hex_a8.hex_27.Def_TaoFivePrimes_RHBatch01DirichletValues32
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ c : Nat, c < 53 → ∀ j : Nat, j < 16 →
  let n : Nat := 49153+16*c+j
  let v := RHBatch01DirichletArithmetic.compute n
  let p : Nat := (((RHBatch01DirichletValues32.rows[c/32]?).getD [])[16*(c%32)+j]?).getD 0
  RHBatch01DirichletArithmetic.guard n v=true ∧
  2*(RHBatch01DirichletArithmetic.delta n).natAbs+2^100≤RHBatch01LogData.D ∧ RHBatch01DirichletArithmetic.bin n≤928 ∧
  v.gammaRe=((p%2^160:Nat):Int)-2^159 ∧
  v.gammaIm=((p/2^160%2^160:Nat):Int)-2^159 ∧
  RHBatch01DirichletArithmetic.delta n=((p/(2^160)^2%2^160:Nat):Int)-2^159 ∧
  RHBatch01DirichletArithmetic.bin n=p/(2^160)^3 := by
  first | rfl | decide
