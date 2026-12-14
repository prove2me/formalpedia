-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_dirichlet_arithmetic32
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:44.320462+00:00
-- url     : https://prove2.me/submissions/227ba998-24e8-44a3-b64f-4019e699cd09

import Mathlib
import Definitions.hex_d6.hex_21.Def_TaoFivePrimes_RHHighDirichletArithmetic
import Definitions.hex_c1.hex_98.Def_TaoFivePrimes_RHHighDirichletValues32
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ c : Nat, c < 53 → ∀ j : Nat, j < 16 →
  let n : Nat := 49153+16*c+j
  let v := RHHighDirichletArithmetic.compute n
  let p : Nat := (((RHHighDirichletValues32.rows[c/32]?).getD [])[16*(c%32)+j]?).getD 0
  RHHighDirichletArithmetic.guard n v=true ∧
  2*(RHHighDirichletArithmetic.delta n).natAbs+2^100≤RHHighLogData.D ∧ RHHighDirichletArithmetic.bin n≤928 ∧
  v.gammaRe=((p%2^160:Nat):Int)-2^159 ∧
  v.gammaIm=((p/2^160%2^160:Nat):Int)-2^159 ∧
  RHHighDirichletArithmetic.delta n=((p/(2^160)^2%2^160:Nat):Int)-2^159 ∧
  RHHighDirichletArithmetic.bin n=p/(2^160)^3 := by
  first | rfl | decide
