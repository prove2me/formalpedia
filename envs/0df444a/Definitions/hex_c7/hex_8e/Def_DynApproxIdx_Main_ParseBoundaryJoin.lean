-- Prove2me | Definitions.hex_c7.hex_8e.Def_DynApproxIdx_Main_ParseBoundaryJoin
-- name    : DynApproxIdx_Main_ParseBoundaryJoin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:09:46.775985+00:00
-- url     : https://prove2.me/theorems/c78e30f6-5c39-59bb-83df-ecda64dca615
-- title:
--   Compressed boundary joins and a native word-RAM run-fusion kernel
-- statement:
--   Two boundary cursors store the encoded left and right sides. The run join combines equal boundary symbols, the half join uses the raw endpoint classes to identify a new pair. A six-instruction word-RAM kernel detects equal canonical identifiers and updates the right arity. Its specification quantifies over embeddings, input words and arbitrary initial machine configurations.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, the RunCompress and HalfCompress operators and the local behavior of a fragment under concatenation or splitting. Joining independently encoded sides by looking at their two boundary rows. Includes a native word-RAM arity fusion.

import Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression
import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine

namespace DynApproxIdx.Main

abbrev ParseRunRow := ParseSymbol × ℕ

/-- Prepend a maximal positive run to an encoded right context by inspecting
only its first row. The additional lengths are symbol counts, not node counts. -/
def prependRunRow (a : ParseRunRow) : List ParseRunRow → List ParseRunRow
  | [] => [a]
  | b::bs => if a.1=b.1 then (a.1,a.2+b.2)::bs else a::b::bs

/-- A boundary cursor provides a reversed list of left rows and a forward list
of right rows. This step inspects at most one row on either side. -/
def joinRunEnds : List ParseRunRow → List ParseRunRow → List ParseRunRow × List ParseRunRow
  | [],rhs => ([],rhs)
  | a::ls,rhs => (ls,prependRunRow a rhs)

/-- Half-compression can replace the last and first output tokens by one pair.
Its side test uses the raw input endpoints for this level. -/
def joinHalfEnds (side : Finset ParseSymbol) (x y : Option ParseSymbol) :
    List ParseSymbol → List ParseSymbol → List ParseSymbol × List ParseSymbol
  | a::ls,b::rs =>
      match x,y with
      | some u,some v =>
        if u∈side ∧ v∉side then (ls,.pair u v ::rs) else (a::ls,b::rs)
      | _,_ => (a::ls,b::rs)
  | l,r => (l,r)

def closeParseCursor {α : Type} (z : List α × List α) := z.1.reverse ++ z.2

/-- Six branch-free instructions for fusing nonempty boundary rows at a run
cut. Registers 0 and 1 carry canonical symbol identifiers, 2 and 3 carry
the left/right arities. Register 4 returns the equality bit, register 3 the
new right arity. Register 5 is scratch space. -/
def runFusionKernel : DynBrooks.Program :=
  [.sub 4 0 1,.udiv 4 4 4,.one 5,.sub 4 5 4,.mul 5 4 2,.add 3 3 5]

/-- Every embedding and initial memory, with an exact step count and a frame
for all memory outside the output and scratch cells during the entire segment. -/
def RunFusionKernelSpec : Prop :=
  ∀ (R : DynBrooks.Program) (entry : ℕ),
    (∀ i < 6, R[entry+i]?=runFusionKernel[i]?) →
    ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : DynBrooks.Config w), 0 < w → c.pc=entry →
    let d := DynBrooks.run R ω c 6
    d.pc=entry+6 ∧
    d.mem 4=(if c.mem 0=c.mem 1 then 1 else 0) ∧
    d.mem 3=(if c.mem 0=c.mem 1 then c.mem 2 + c.mem 3 else c.mem 3) ∧
    (c.mem 0=c.mem 1 → (c.mem 2).toNat+(c.mem 3).toNat < 2^w →
      (d.mem 3).toNat=(c.mem 2).toNat+(c.mem 3).toNat) ∧
    (∀ t < 6, ¬DynBrooks.IsCompleted R (DynBrooks.run R ω c t)) ∧
    ∀ t ≤ 6, let v := DynBrooks.run R ω c t
      v.pc=entry+t ∧ v.input=c.input ∧ v.output=c.output ∧ v.coinPos=c.coinPos ∧
      ∀ i, i≠3 → i≠4 → i≠5 → v.mem i=c.mem i

end DynApproxIdx.Main


