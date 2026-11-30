-- Prove2me | Definitions.hex_94.hex_b4.Def_CB_69
-- name    : CB_69
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:52:02.654643+00:00
-- url     : https://prove2.me/theorems/94b4f6dd-f066-5cf6-947c-607fd3e23248
-- title:
--   Coordinating Boundaries library, part 69
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Stub:CoordBoundaries.Throughput.M1.exists_cfg` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_29`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_39.hex_e7.Def_CB_29

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1
open Alg Smp
theorem exists_cfg : ∃ cfgF : ℕ × ℕ × PartL × LInst → CfgL,
    ComputableInPolyTime cfgF (encPair encNat (encPair encUnary (encPair encPL encL))) encCfg ∧
    ∃ e : ℕ → ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL), PartOf pl P →
      ∀ fuel : ℕ, (I.n + 2) ^ e K ≤ fuel → CfgOK I P K (cfgF (K, fuel, pl, ofInst I)) := by
  first
  | exact @CoordBoundaries.Throughput.M1.exists_cfg'
  | exact CoordBoundaries.Throughput.M1.exists_cfg'
  | (apply CoordBoundaries.Throughput.M1.exists_cfg' <;> assumption)
end CoordBoundaries.Throughput.M1
end


