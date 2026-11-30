-- Prove2me | Definitions.hex_53.hex_25.Def_CB_83
-- name    : CB_83
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:01:58.618864+00:00
-- url     : https://prove2.me/theorems/53255607-61c5-51d2-9014-df6939b87804
-- title:
--   Coordinating Boundaries library, part 83
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Main`, `Stub:CoordBoundaries.Throughput.M2.exists_cc` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_60`, `Definitions.Def_CB_79`, `Definitions.Def_CB_82`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ab.hex_19.Def_CB_60
import Definitions.hex_bb.hex_f0.Def_CB_79
import Definitions.hex_9f.hex_28.Def_CB_82

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
theorem exists_cc' : ∃ cc : ℕ × ℕ × ℕ × LInst × List Bool → LSched,
    ComputableInPolyTime cc (encPair encNat (encPair encNat (encPair encUnary (encPair encL encBits))))
      encS ∧
    (∀ x, feasB x.2.2.2.1 (cc x) = true) ∧
    ∀ q : ℕ, 1 ≤ q → ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ k fuel R : ℕ, OPT I ≤ k →
      (I.n + 2) ^ e * (I.T + 2) * 16 ^ k ≤ fuel → fuel ≤ R →
      (1 - 1 / (q : ℝ)) * (OPT I : ℝ) ≤
        avgC R (fun cs => ((cc (q, k, fuel, ofInst I, cs)).length : ℝ)) :=
  ⟨CC.ccAlg, CC.ccAlg_poly, fun x => Alg.Exact.feasB_clean _ _,
    fun q hq => ⟨8 + 3 * q, CC.cc_correct q hq⟩⟩
end CoordBoundaries.Throughput.M2
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
theorem exists_cc : ∃ cc : ℕ × ℕ × ℕ × LInst × List Bool → LSched,
    ComputableInPolyTime cc (encPair encNat (encPair encNat (encPair encUnary (encPair encL encBits))))
      encS ∧
    (∀ x, feasB x.2.2.2.1 (cc x) = true) ∧
    ∀ q : ℕ, 1 ≤ q → ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ k fuel R : ℕ, OPT I ≤ k →
      (I.n + 2) ^ e * (I.T + 2) * 16 ^ k ≤ fuel → fuel ≤ R →
      (1 - 1 / (q : ℝ)) * (OPT I : ℝ) ≤
        avgC R (fun cs => ((cc (q, k, fuel, ofInst I, cs)).length : ℝ)) := by
  first
  | exact @CoordBoundaries.Throughput.M2.exists_cc'
  | exact CoordBoundaries.Throughput.M2.exists_cc'
  | (apply CoordBoundaries.Throughput.M2.exists_cc' <;> assumption)
end CoordBoundaries.Throughput.M2
end


