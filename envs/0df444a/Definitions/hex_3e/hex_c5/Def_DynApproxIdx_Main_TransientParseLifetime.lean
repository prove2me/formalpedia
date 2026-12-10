-- Prove2me | Definitions.hex_3e.hex_c5.Def_DynApproxIdx_Main_TransientParseLifetime
-- name    : DynApproxIdx_Main_TransientParseLifetime
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T10:14:43.32826+00:00
-- url     : https://prove2.me/theorems/3ec5dec1-e6a3-538b-a2e8-d3d03f2ad17c
-- title:
--   Persistent and per-query side caches in a chronological recompression phase
-- statement:
--   During a fixed sequence of requests, persistent operations retain all observed round-and-name sides. A temporary query sees previously retained sides and fills missing entries in its own cache, which can be discarded afterwards. If a single-table evaluation of each request fails with probability at most ε, the probability of any failure on the chronological word tape is at most the number of requests times ε. For the actual run/half parses of workload fragments, at most 4s+1 requests, and a logarithmic depth with four additional confidence powers, the lifetime failure probability is at most the inverse scale to the requested power.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5 and Appendix B, consistent partition choices for the text and transient query patterns.

import Definitions.hex_1b.hex_e9.Def_DynApproxIdx_Main_OnlineParseTranscript
namespace DynApproxIdx.Main.TransientParseLifetime
open DeferredParseSides OnlineParseTranscript ForestPartitionTape
open scoped ENNReal

/-- Return the result and the exact keys consulted along this path. -/
def visit {α κ β : Type} [DecidableEq α] (label : α→κ) : Reads α β→Reads κ (β×Finset α)
  | .ret x=>.ret (x,∅)
  | .ask k p q=>.ask (label k)
    ((visit label p).bind fun v=>.ret (v.1,insert k v.2))
    ((visit label q).bind fun v=>.ret (v.1,insert k v.2))

abbrev Request (ι α : Type) := Option ι × Reads α Bool

/-- A permanent request extends the retained cache. A temporary query uses
the retained entries and a query-local table for every missing entry.
Use distinct labels for the separate temporary queries in a lifetime. -/
def executeRequests {ι α : Type} [DecidableEq α] : List (Request ι α) → Finset α → Reads (Option ι × α) Bool
  | [],_=>.ret false
  | (tag,p)::tail,seen=>
    let label:=fun k=>(if k∈seen then none else tag,k)
    (visit label p).bind fun v=>
      (executeRequests tail (if tag.isNone then seen∪v.2 else seen)).bind fun other=>.ret (v.1 || other)

def query {α β} (p : Reads α β) (bad : β→Bool) := p.bind (fun x=>Reads.ret (bad x))

def parseRequests {ι : Type} (U : Finset ParseSymbol) (r : ℕ) (jobs : List (Option ι × ParseForest)) :=
  jobs.map fun (tag,f)=>(tag,query (batch U r f) (fun result=>decide (0<forestEdges result)))

def LifetimeLaw : Prop :=
  ∀ (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] (jobs : List (Request ι α)) (ε : ℝ≥0∞),
    (∀j∈jobs,((PMF.uniformOfFintype (World α)).map fun env=>j.2.eval env) true ≤ ε) →
    ∀ (n w : ℕ) (addr : Fin n→ℕ),Function.Injective addr → 0<w → depth (executeRequests jobs ∅).plan ≤ n →
      DynBrooks.coinMeasure w {ω | fromTape addr (executeRequests jobs ∅) ω=true} ≤ jobs.length*ε

def ParseLifetimeBound : Prop :=
  ∀ (k s b : ℕ) (ops : List Op),1 ≤ k → RestrictedSeq k s ops →
    let r:=3*((b+4+16)*Nat.clog 2 s)
    let f:=workloadForest s ops
    let U:=possibleSymbols r f
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (jobs : List (Option ι×ParseForest)),jobs.length ≤ 4*s+1 →
      (∀j∈jobs,∀x∈j.2,x∈f) → ∀ (n w : ℕ) (addr : Fin n→ℕ),
        Function.Injective addr → 0<w → depth (executeRequests (parseRequests U r jobs) ∅).plan ≤ n →
        DynBrooks.coinMeasure w {ω | fromTape addr (executeRequests (parseRequests U r jobs) ∅) ω=true} ≤
          ENNReal.ofReal (1/(s:ℝ)^b)

end DynApproxIdx.Main.TransientParseLifetime


