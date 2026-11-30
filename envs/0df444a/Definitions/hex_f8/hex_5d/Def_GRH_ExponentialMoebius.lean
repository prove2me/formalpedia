-- Prove2me | Definitions.hex_f8.hex_5d.Def_GRH_ExponentialMoebius
-- name    : GRH_ExponentialMoebius
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-27T09:10:36.983744+00:00
-- url     : https://prove2.me/theorems/f85d68e0-bc9d-4587-be6e-a218298f6c78
-- title:
--   Cube-root logarithmic weights and a divisor cutoff for Möbius sums
-- statement:
--   Write u(N)=(1+log(N+1))^(1/3), W_c(N)=exp(c u(N)) and Y=floor(exp(u(N)^2)). The window records Y²≤N, the comparison between log Y and u(N)², and bounds on W_c(N) against Y and the weight at floor(N/Y).
-- source:
--   Supporting the centered Möbius bilinear power bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 and its logarithmic moment condition at https://prove2.me/theorems/dc075733-a4ad-495a-b1aa-86b9b3f4b395 .

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments

namespace GRH.ExponentialMoebius
open GRH.LogarithmicMoebius
noncomputable section

def rootLog (n : ℕ) : ℝ := (scale n)^((1:ℝ)/3)
def damping (c : ℝ) (n : ℕ) : ℝ := Real.exp (c*rootLog n)
def splitPoint (n : ℕ) : ℕ := ⌊Real.exp ((rootLog n)^2)⌋₊

structure Window (c : ℝ) (n : ℕ) : Prop where
  two_le : 2 ≤ splitPoint n
  square_le : splitPoint n * splitPoint n ≤ n
  weight_le : damping c n ≤ (splitPoint n:ℝ)
  log_lower : rootLog n ^ 2 ≤ Real.log ((splitPoint n:ℝ)+1)
  log_upper : Real.log (splitPoint n:ℝ) ≤ rootLog n ^ 2
  near_weight : damping c n ≤ Real.exp 1 * damping c (n/splitPoint n)

end
end GRH.ExponentialMoebius


