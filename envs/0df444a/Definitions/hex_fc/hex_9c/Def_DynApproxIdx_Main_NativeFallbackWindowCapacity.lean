-- Prove2me | Definitions.hex_fc.hex_9c.Def_DynApproxIdx_Main_NativeFallbackWindowCapacity
-- name    : DynApproxIdx_Main_NativeFallbackWindowCapacity
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:31:29.407346+00:00
-- url     : https://prove2.me/theorems/fc9cce96-8983-5021-bd3f-4f753f68853b
-- title:
--   Fallback address capacity for every restricted workload
-- statement:
--   Let $k\ge1$ and let $\sigma$ be a restricted sequence at scale $s$. Define
--   $$U=16384s^2,\quad M=\operatorname{maxLen}(k,\sigma)+k+1,\quad N=|\sigma|.$$
--   The inverse vocabulary, two buffers and the search workspace fit in the word universe. An allocation cursor starting at $250000s^2$ has room for the remaining edits at every prefix that respects the per-edit growth bound. The buffer length is at most $5s$, and both logarithmic allocation factors have explicit bounds in terms of $s$.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger

namespace DynApproxIdx.Main.NativeFallbackWindowCapacity
open RangeTree.RAM (cap)
open FixedScaleDispatch (overhead)
open NativeEnterRejectedMode (width middle descriptor pattern snapshot scratch)
open NativeFallbackImage (growth editCost queryCost nameBound spliceBound)

/-- Physical addresses are computed from the scale in the header. The arena
reserves addresses only. The ledger counts actual nonzero cells separately. -/
def arena (s : ℕ) := 16384 * s^2
def inverse (s : ℕ) := 70 * arena s
def initialTop (s : ℕ) := 250000 * s^2

/-- The two quantities used in the fallback ledger are accounting bounds.
Neither is an input to the machine. -/
def perEdit (s M : ℕ) := growth (arena s) M
def peak (s M : ℕ) := max overhead (max (editCost (arena s) M) (queryCost M))

/-- The numerical part of the fallback invariant, including room for an
arbitrary prefix of the allocated edit budget and all the remaining edits. -/
structure Room (s sc M N : ℕ) : Prop where
  scale : 2 ≤ s
  bound : M ≤ 5*s
  count : N ≤ 4*s
  size : 256 ≤ arena s
  cursor : 160 < initialTop s
  names : N + 9 ≤ arena s
  windows : M ≤ arena s
  widthEnd : width (arena s) + arena s ≤ middle (arena s)
  middleEnd : middle (arena s) + 3 ≤ descriptor (arena s)
  descriptorEnd : descriptor (arena s) + 6 ≤ inverse s
  inverseEnd : inverse s + N + 3 ≤ pattern (arena s) (inverse s)
  patternEnd : pattern (arena s) (inverse s) + M ≤ snapshot (arena s) (inverse s)
  snapshotEnd : snapshot (arena s) (inverse s) + M ≤ scratch (arena s) (inverse s)
  scratchEnd : scratch (arena s) (inverse s) + 28 < cap sc
  radix : 3 ≤ sc+1 ∧ (sc+1)^3 < cap sc
  remaining : ∀ n top, n ≤ N → top ≤ initialTop s + n * perEdit s M →
    top + (N-n) * perEdit s M ≤ width (arena s)
  nameLog : nameBound (arena s) ≤ 16 + 2 * Nat.log 2 s
  spliceLog : spliceBound M ≤ 5 + Nat.log 2 s
  dispatch : overhead ≤ peak s M
  edit : editCost (arena s) M ≤ peak s M
  query : queryCost M ≤ peak s M

def Spec : Prop :=
  ∀ (k s : ℕ) (σ : List Op), 1 ≤ k → RestrictedSeq k s σ →
    Room s (s + maxLen k σ + maxWord σ) (maxLen k σ + k + 1) σ.length

end DynApproxIdx.Main.NativeFallbackWindowCapacity


