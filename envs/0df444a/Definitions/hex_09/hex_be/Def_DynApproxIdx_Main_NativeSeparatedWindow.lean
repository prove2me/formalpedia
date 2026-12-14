-- Prove2me | Definitions.hex_09.hex_be.Def_DynApproxIdx_Main_NativeSeparatedWindow
-- name    : DynApproxIdx_Main_NativeSeparatedWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:53:41.653134+00:00
-- url     : https://prove2.me/theorems/09beb55f-3fe2-5cd7-8f43-4437572f8d1f
-- title:
--   Disjoint raw storage beyond the indexed parse and query workspaces
-- statement:
--   For each fixed level parameter b and every restricted workload at scale $s\ge512(b+16)^2$, take the raw layout at internal scale $s^2$. The full transient query region lies below the raw allocation cursor, and the raw capacity inequalities and word bounds hold. For an absolute D the raw edit time is bounded by $D\log_2^2 s$ and the raw ledger cost by $Ds\log_2^2 s$.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_fc.hex_9c.Def_DynApproxIdx_Main_NativeFallbackWindowCapacity
import Definitions.hex_38.hex_b7.Def_DynApproxIdx_Main_FixedScaleQueryArena

namespace DynApproxIdx.Main.NativeSeparatedWindow
open RangeTree.RAM (cap)
open FixedScaleController (levels arenaSize firstSource)
open NativeFallbackWindowCapacity (Room initialTop arena perEdit peak)
open NativeFallbackImage (editCost)
open FixedScaleQueryArena (limit)

def threshold (b : ℕ) := 512*(b+16)^2

/-- All indexed work, including temporary pattern companion planes, lies
below the first raw allocation. The raw layout uses scale squared. -/
structure Layout (b s sc : ℕ) : Prop where
  positive : 0 < levels b s
  source : firstSource b s ≤ arenaSize b 1 s
  separated : 82*limit (arenaSize b 1 s) (levels b s)+32 < initialTop (s^2)
  capacity : initialTop (s^2) < cap sc
  radix : (arenaSize b 1 s)^3 < cap sc
  scale : s^2 < cap sc

/-- Address separation costs only a constant factor in the logarithms.
The time and occupied-space bounds use the original scale. -/
def Spec : Prop :=
  ∃ D : ℝ, 0<D ∧ ∀ (k s b : ℕ) (σ : List Op), 1≤k → RestrictedSeq k s σ →
    threshold b ≤ s →
    let sc := s+maxLen k σ+maxWord σ
    let M := maxLen k σ+k+1
    let L := Real.logb 2 s
    let N := σ.length
    Layout b s sc ∧ Room (s^2) sc M N ∧
    (editCost (arena (s^2)) M : ℝ) ≤ D*L^2 ∧
    ((129+N*perEdit (s^2) M+2*M+8+peak (s^2) M : ℕ) : ℝ) ≤ D*s*L^2
end DynApproxIdx.Main.NativeSeparatedWindow


