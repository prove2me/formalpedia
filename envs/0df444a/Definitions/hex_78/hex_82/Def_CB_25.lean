-- Prove2me | Definitions.hex_78.hex_82.Def_CB_25
-- name    : CB_25
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:48:52.782163+00:00
-- url     : https://prove2.me/theorems/78823f74-6df4-5101-9a87-d4dc862324ad
-- title:
--   Coordinating Boundaries library, part 25
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.Iface.Match` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_24`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_e1.hex_80.Def_CB_24

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.BM
def IsMatchingL (E M : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ M, e ∈ E) ∧ (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup
theorem exists_maxMatch : ∃ mm : List (ℕ × ℕ) → List (ℕ × ℕ),
    ComputableInPolyTime mm (encList (encPair encNat encNat)) (encList (encPair encNat encNat)) ∧
    ∀ E, IsMatchingL E (mm E) ∧ ∀ M, IsMatchingL E M → M.length ≤ (mm E).length :=
  ⟨maxMatch, maxMatch_poly, fun E => ⟨(maxMatch_spec E).1, (maxMatch_spec E).2⟩⟩
end CoordBoundaries.Throughput.BM
end


