-- Prove2me | Definitions.hex_65.hex_88.Def_CB_70
-- name    : CB_70
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:22:10.379307+00:00
-- url     : https://prove2.me/theorems/65886fba-9625-5b94-9cd7-a8b60b9382da
-- title:
--   Coordinating Boundaries library, part 70
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Stub:CoordBoundaries.Throughput.M1.exists_lp1` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_42`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_45.hex_bb.Def_CB_42

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1
open Alg Smp
theorem exists_lp1 : ∃ lp1 : PartL × CfgL × LInst → Option (List (List (ℕ × ℕ)) × PiL),
    ComputableInPolyTime lp1 (encPair encPL (encPair encCfg encL)) (encOption (encPair encXQ encPiL)) ∧
    ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL) (cfg : CfgL), PartOf pl P →
      CfgOK I P K cfg → ∃ xq πq, lp1 (pl, cfg, ofInst I) = some (xq, πq) ∧
        ∃ (s : ConfigSol I P K) (π : Finset (Fin P.len) → Tuple I P → ℝ),
          Rep I P K cfg xq πq s π ∧ s.FullConsistent π ∧
          ∀ (q Δ : ℕ) (O : Sched I), P.Certifies q Δ K O → ((scheduled O).card : ℝ) ≤ s.F := by
  first
  | exact @CoordBoundaries.Throughput.M1.exists_lp1'
  | exact CoordBoundaries.Throughput.M1.exists_lp1'
  | (apply CoordBoundaries.Throughput.M1.exists_lp1' <;> assumption)
end CoordBoundaries.Throughput.M1
end


