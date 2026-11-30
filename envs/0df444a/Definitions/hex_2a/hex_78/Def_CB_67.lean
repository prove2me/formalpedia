-- Prove2me | Definitions.hex_2a.hex_78.Def_CB_67
-- name    : CB_67
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:21:12.268436+00:00
-- url     : https://prove2.me/theorems/2a786117-676d-51bb-b2da-2a2fbcf51df7
-- title:
--   Coordinating Boundaries library, part 67
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Stub:CoordBoundaries.Throughput.Alg.feasB_nil`, `Stub:CoordBoundaries.Throughput.Alg.feasB_better`, `Stub:CoordBoundaries.Throughput.Alg.better_ge_left`, `Stub:CoordBoundaries.Throughput.Alg.better_ge_right` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_22`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_96.hex_96.Def_CB_22

section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
theorem feasB_nil (L : LInst) : feasB L [] = true := by
  first
  | exact @CoordBoundaries.Throughput.Alg.feasB_nil'
  | exact CoordBoundaries.Throughput.Alg.feasB_nil'
  | (apply CoordBoundaries.Throughput.Alg.feasB_nil' <;> assumption)
end CoordBoundaries.Throughput.Alg
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
theorem feasB_better (L : LInst) (s t : LSched) : feasB L (better L s t) = true := by
  first
  | exact @CoordBoundaries.Throughput.Alg.feasB_better'
  | exact CoordBoundaries.Throughput.Alg.feasB_better'
  | (apply CoordBoundaries.Throughput.Alg.feasB_better' <;> assumption)
end CoordBoundaries.Throughput.Alg
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
theorem better_ge_left (L : LInst) (s t : LSched) :
    (clean L s).length ≤ (better L s t).length := by
  first
  | exact @CoordBoundaries.Throughput.Alg.better_ge_left'
  | exact CoordBoundaries.Throughput.Alg.better_ge_left'
  | (apply CoordBoundaries.Throughput.Alg.better_ge_left' <;> assumption)
end CoordBoundaries.Throughput.Alg
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
theorem better_ge_right (L : LInst) (s t : LSched) :
    (clean L t).length ≤ (better L s t).length := by
  first
  | exact @CoordBoundaries.Throughput.Alg.better_ge_right'
  | exact CoordBoundaries.Throughput.Alg.better_ge_right'
  | (apply CoordBoundaries.Throughput.Alg.better_ge_right' <;> assumption)
end CoordBoundaries.Throughput.Alg
end


