-- Prove2me | Definitions.hex_9f.hex_ae.Def_CB_92
-- name    : CB_92
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:07:30.921145+00:00
-- url     : https://prove2.me/theorems/9fae95b6-30f8-5477-bb0e-0e4516f660c1
-- title:
--   Coordinating Boundaries library, part 92
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Stub:CoordBoundaries.Throughput.Alg.exists_exact` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_27`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_8d.hex_f5.Def_CB_27

section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
theorem exists_exact : ∃ (ex : ℕ × ℕ × LInst → LSched) (e : ℕ → ℕ),
    ComputableInPolyTime ex (encPair encNat (encPair encUnary encL)) encS ∧
    (∀ x, feasB x.2.2 (ex x) = true) ∧
    ∀ I : Instance, I.Valid → ∀ H fuel : ℕ, OPT I < H → (I.n + 2) ^ e H ≤ fuel →
      OPT I ≤ (ex (H, fuel, ofInst I)).length := by
  first
  | exact @CoordBoundaries.Throughput.Alg.exists_exact'
  | exact CoordBoundaries.Throughput.Alg.exists_exact'
  | (apply CoordBoundaries.Throughput.Alg.exists_exact' <;> assumption)
end CoordBoundaries.Throughput.Alg
end


