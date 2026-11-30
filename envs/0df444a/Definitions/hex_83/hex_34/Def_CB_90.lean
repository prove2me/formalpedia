-- Prove2me | Definitions.hex_83.hex_34.Def_CB_90
-- name    : CB_90
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:59:46.004126+00:00
-- url     : https://prove2.me/theorems/833434d3-7535-5ab8-87db-8f50773c1015
-- title:
--   Coordinating Boundaries library, part 90
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.COLWIT.WFinal`, `Stub:CoordBoundaries.Throughput.M2.exists_wit` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_88`, `Definitions.Def_CB_89`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_d4.hex_a2.Def_CB_88
import Definitions.hex_e0.hex_65.Def_CB_89

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
theorem exists_wit' : ∃ wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched,
    ComputableInPolyTime wit encWitIn encS ∧
    ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (k : Fin P.len)
      (C : Finset (Fin I.n)), (∃ w, P.WitnessIn k C w) → C.card ≤ c * (Nat.log 2 I.T + 1) →
      ∀ fuel : ℕ, ((I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
        P.WitnessIn k C (schedOf I (wit (fuel, P.lo k, P.hi k, jl C, ofInst I))) :=
  ⟨CW.wit, CW.wit_poly, CW.wit_spec⟩
end CoordBoundaries.Throughput.M2
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
theorem exists_wit : ∃ wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched,
    ComputableInPolyTime wit encWitIn encS ∧
    ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (k : Fin P.len)
      (C : Finset (Fin I.n)), (∃ w, P.WitnessIn k C w) → C.card ≤ c * (Nat.log 2 I.T + 1) →
      ∀ fuel : ℕ, ((I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
        P.WitnessIn k C (schedOf I (wit (fuel, P.lo k, P.hi k, jl C, ofInst I))) := by
  first
  | exact @CoordBoundaries.Throughput.M2.exists_wit'
  | exact CoordBoundaries.Throughput.M2.exists_wit'
  | (apply CoordBoundaries.Throughput.M2.exists_wit' <;> assumption)
end CoordBoundaries.Throughput.M2
end


