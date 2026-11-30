-- Prove2me | Definitions.hex_fa.hex_91.Def_CB_61
-- name    : CB_61
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:18:09.042127+00:00
-- url     : https://prove2.me/theorems/fa91fd15-1793-50a7-9960-53cc35e205a0
-- title:
--   Coordinating Boundaries library, part 61
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Stub:CoordBoundaries.Throughput.Wrap.wrap`, `Stub:CoordBoundaries.Throughput.Wrap.avg_prefix` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_16`, `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_8d.hex_69.Def_CB_16
import Definitions.hex_ea.hex_46.Def_CB_17

section
open Classical Turing Turing.MultiTapeTM CongruencyTU
namespace CoordBoundaries.Throughput.Wrap
theorem wrap (G : List ℤ × List Bool → List ℤ)
    (hG : ComputableInPolyTime G (encPair (encList encIntBin) encBits) (encList encIntBin))
    (r : Polynomial ℕ) (hout : ∀ (y : List ℤ) (cs : List Bool), ∀ z ∈ G (y, cs), z.natAbs ≤ maxAbs y) :
    ∃ p0 : Polynomial ℕ, ∀ (mode : Bool) (k c : ℕ), ∃ (P : Program) (q : Polynomial ℕ) (c' : ℕ),
      ∀ p : Polynomial ℕ, (∀ x, p0.eval x ≤ p.eval x) → ∀ I : Instance, I.Valid →
        r.eval (bitSize (padIn mode k c I)) ≤ (max 1 (vOf mode I)) ^ c' * p.eval (N I) ∧
        ∀ cs : Fin ((max 1 (vOf mode I)) ^ c' * p.eval (N I)) → Bool,
          RunBounded P noOracle (extendCoins cs) (enc I) ((max 1 (vOf mode I)) ^ c' * p.eval (N I)) q 0 ∧
          outputAfter P noOracle (extendCoins cs) (enc I) ((max 1 (vOf mode I)) ^ c' * p.eval (N I)) =
            G (padIn mode k c I, List.ofFn (fun i : Fin (r.eval (bitSize (padIn mode k c I))) =>
              extendCoins cs i)) := by
  first
  | exact @CoordBoundaries.Throughput.WrapImpl.wrap_proof
  | exact CoordBoundaries.Throughput.WrapImpl.wrap_proof
  | (apply CoordBoundaries.Throughput.WrapImpl.wrap_proof <;> assumption)
end CoordBoundaries.Throughput.Wrap
end
section
open Classical Turing Turing.MultiTapeTM CongruencyTU
namespace CoordBoundaries.Throughput.Wrap
theorem avg_prefix (R B : ℕ) (h : R ≤ B) (F : List Bool → ℝ) :
    (∑ cs : Fin B → Bool, F (List.ofFn (fun i : Fin R => extendCoins cs i))) / 2 ^ B =
      (∑ d : Fin R → Bool, F (List.ofFn d)) / 2 ^ R := by
  first
  | exact @CoordBoundaries.Throughput.WrapImpl.avg_prefix_proof
  | exact CoordBoundaries.Throughput.WrapImpl.avg_prefix_proof
  | (apply CoordBoundaries.Throughput.WrapImpl.avg_prefix_proof <;> assumption)
end CoordBoundaries.Throughput.Wrap
end


