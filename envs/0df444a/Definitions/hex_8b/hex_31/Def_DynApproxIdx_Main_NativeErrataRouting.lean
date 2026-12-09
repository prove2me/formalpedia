-- Prove2me | Definitions.hex_8b.hex_31.Def_DynApproxIdx_Main_NativeErrataRouting
-- name    : DynApproxIdx_Main_NativeErrataRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:05:23.566335+00:00
-- url     : https://prove2.me/theorems/8b317839-a116-5ba8-9ad0-862a1377df0e
-- title:
--   Flat weighted errata search tree, precomputed outcomes, and native lookup
-- statement:
--   An actual relocatable 18-instruction RAM program finds the index of the precomputed route for a numeric tag. Its immutable preorder image uses exactly eight words per weighted item plus four, and it takes at most 13 times the actual weighted search depth plus four instructions. Each intermediate state preserves input, output, coin position, and all memory outside six scratch addresses.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted-group dictionary dispatch on a word RAM.

import Definitions.hex_c8.hex_d7.Def_DynApproxIdx_Main_ErrataRankTrace
import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine
namespace DynApproxIdx.Main.NativeErrataRouting
open WeightedGroups GroupRouting DynBrooks

/-- Four words per node, including external leaves. Equality and an external
leaf both return the current node's address, identifying a precomputed route. -/
def words : Tree → ℕ
  | .empty => 4
  | .node a _ b => 4+words a+words b

def image (base : ℕ) : Tree → List ℕ
  | .empty => [0,0,0,0]
  | .node a t b => [1,t.1,base+4,base+4+words a] ++ image (base+4) a ++ image (base+4+words a) b

def answer (q base : ℕ) : Tree → ℕ
  | .empty => base
  | .node l x r =>
    if q<x.1 then answer q (base+4) l
    else if x.1<q then answer q (base+4+words l) r else base

/-- Each address's immutable answer can be generated without knowing the query. -/
def catalog (base : ℕ) (k : Route → Route) : Tree → List (ℕ × Route)
  | .empty => [(base,k ⟨[],none,[],0⟩)]
  | .node l x r =>
    [(base,k ⟨[.sub l],some x,[.sub r],1⟩)] ++
      catalog (base+4) (fun g => k ⟨g.lower,g.equal,g.upper++[.one x,.sub r],g.steps+1⟩) l ++
      catalog (base+4+words l) (fun g => k ⟨[.sub l,.one x]++g.lower,g.equal,g.upper,g.steps+1⟩) r

/-- Scratch registers are addressed relative to p. Register 0 is the node
pointer and receives the route handle. Register 1 is the numeric query.
Registers 2,3,4,5 are scratch. All memory reads are from the immutable image. -/
def code (p e done : ℕ) : Program :=
  [.one (p+2), .load (p+3) p, .sub (p+3) (p+3) (p+2), .bltz (p+3) done,
   .add (p+4) p (p+2), .load (p+5) (p+4), .sub (p+3) (p+1) (p+5), .bltz (p+3) (e+11),
   .sub (p+3) (p+5) (p+1), .bltz (p+3) (e+14), .jmp done,
   .add (p+4) (p+4) (p+2), .load p (p+4), .jmp (e+1),
   .add (p+4) (p+4) (p+2), .add (p+4) (p+4) (p+2), .load p (p+4), .jmp (e+1)]

def stored {w : ℕ} (mem : ℕ → BitVec w) (base : ℕ) (xs : List ℕ) :=
  ∀ i (hi : i<xs.length), mem (base+i)=BitVec.ofNat w xs[i]
end DynApproxIdx.Main.NativeErrataRouting


