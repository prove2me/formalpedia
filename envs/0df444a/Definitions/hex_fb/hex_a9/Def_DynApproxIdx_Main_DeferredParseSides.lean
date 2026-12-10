-- Prove2me | Definitions.hex_fb.hex_a9.Def_DynApproxIdx_Main_DeferredParseSides
-- name    : DynApproxIdx_Main_DeferredParseSides
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T08:11:37.805209+00:00
-- url     : https://prove2.me/theorems/fba96488-a35a-5742-b710-7a3d4745bca2
-- title:
--   Adaptive persistent and temporary recompression coin assignments
-- statement:
--   On any finite set of round-and-signature keys, a bounded adaptive computation that draws a coin on each first use and remembers it has the same full transcript distribution as reading from a uniform table that extends the same partial assignment. A query may independently fill the entries that the persistent computation has never inspected while preserving its joint transcript law with the persistent computation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5 and Appendix B, consistent randomized half-compression partitions for dynamically interned canonical signatures.

import Definitions.hex_33.hex_6c.Def_DynApproxIdx_Main_NativeLazyParseSide

namespace DynApproxIdx.Main.DeferredParseSides

/-- A possibly adaptive finite execution asks for a round and a signature.
The two successor executions may request completely different signatures. -/
inductive Plan (α : Type) where | stop | ask (key : α) (whenFalse whenTrue : Plan α)
abbrev World (α : Type) := α→Bool
abbrev Partial (α : Type) := α→Option Bool
abbrev Transcript (α : Type) := List (α×Bool)
def depth {α} : Plan α→ℕ | .stop=>0 | .ask _ x y=>1+max (depth x) (depth y)
def inspect {α} (w : World α) : Plan α→Transcript α
  | .stop=>[]
  | .ask k x y=>(k,w k)::(if w k then inspect w y else inspect w x)
def overlay {α} (c : Partial α) (w : World α) : World α := fun k=>(c k).getD (w k)

/-- Chronological low bits from successive coin instructions. A cache hit
does not consume the head. Enough bits are supplied for every adaptive path. -/
def execute {α} [DecidableEq α] : Plan α→Partial α→List Bool→Transcript α
  | .stop,_,_=>[]
  | .ask k f t,c,stream=>
    match c k with
    | some b=>(k,b)::(if b then execute t c stream else execute f c stream)
    | none=>
      let b:=stream.headD false
      let c':=Function.update c k (some b)
      (k,b)::(if b then execute t c' stream.tail else execute f c' stream.tail)
noncomputable def coins : ℕ→PMF (List Bool)
  | 0=>PMF.pure []
  | n+1=>(PMF.uniformOfFintype Bool).bind fun b=>(coins n).map (List.cons b)
def complete {α} [DecidableEq α] (p : Plan α) (known spare : World α) : World α := fun k=>
  if k∈(inspect known p).map Prod.fst then known k else spare k
def exchange {α} [DecidableEq α] (p : Plan α) (u : World α×World α) : World α×World α :=
  let keys:=(inspect u.1 p).map Prod.fst
  (complete p u.1 u.2,fun k=>if k∈keys then u.2 k else u.1 k)

/-- Fresh chronological draws with memoization exactly realize a shared,
independent side on every finite active alphabet, including adaptive queries.
An arbitrary fixed partial assignment may be kept. -/
def DeferredCoinsSpec : Prop := ∀ (α : Type) [Fintype α] [DecidableEq α] (p : Plan α) (c : Partial α) (n : ℕ), depth p≤n →
  (coins n).map (execute p c) = (PMF.uniformOfFintype (World α)).map fun w=>inspect (overlay c w) p

/-- After persistent computation inspected an adaptively selected set of
bits, one query may share every inspected value and independently fill the
others. Its joint law with the complete persistent transcript is identical
to a single global table. This applies to each fixed query separately. -/
def TemporaryQuerySpec : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (persistent query : Plan α),
    let U:=PMF.uniformOfFintype (World α)
    (U.bind fun stored=>U.map fun scratch=>(inspect stored persistent,inspect (complete persistent stored scratch) query)) =
      U.map fun stored=>(inspect stored persistent,inspect stored query)

end DynApproxIdx.Main.DeferredParseSides


