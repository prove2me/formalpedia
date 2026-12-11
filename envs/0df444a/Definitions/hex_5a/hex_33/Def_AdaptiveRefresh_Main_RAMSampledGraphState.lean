-- Prove2me | Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
-- name    : AdaptiveRefresh_Main_RAMSampledGraphState
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-11T21:43:55.028336+00:00
-- url     : https://prove2.me/theorems/5a33e163-7435-55cb-b0a9-92247135bfd3
-- title:
--   Sampled-graph memory layout and dispatch state
-- statement:
--   The address ranges, register bases and edge tables describe a packed sampled graph in RAM. The dispatch state records these storage invariants, the input graph, live registers and empty initial history.

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation
/-- Memory layout bases for sampled subgraph maintenance alongside output memory `[0, 3*m]`. -/
structure SampledBases where
  n : ℕ
  m : ℕ
  slotIdxBase : ℕ
  hSlot1Base : ℕ
  degHBase : ℕ
  headHBase : ℕ
  nextHBase : ℕ
  prevHBase : ℕ
  edgeIdBase : ℕ
  edgeUBase : ℕ
  edgeVBase : ℕ
  halfEdgeIdxBase : ℕ

/-- Non-overlapping address ranges for output `[0, 3*m]` and all auxiliary tables. -/
structure DisjointSampledBases (b : SampledBases) : Prop where
  hSlotIdx : 3 * b.m + 1 ≤ b.slotIdxBase
  hhSlot1 : b.slotIdxBase + b.m ≤ b.hSlot1Base
  hdegH : b.hSlot1Base + b.m ≤ b.degHBase
  hheadH : b.degHBase + b.n ≤ b.headHBase
  hnextH : b.headHBase + b.n ≤ b.nextHBase
  hprevH : b.nextHBase + (2 * b.m + 1) ≤ b.prevHBase
  hedgeId : b.prevHBase + (2 * b.m + 1) ≤ b.edgeIdBase
  hedgeU : b.edgeIdBase + b.m ≤ b.edgeUBase
  hedgeV : b.edgeUBase + b.m ≤ b.edgeVBase
  hhalfIdx : b.edgeVBase + b.m ≤ b.halfEdgeIdxBase

/-- Base addresses stored in natural registers `nr 101..110` so all kernels are fixed constants. -/
structure SampledBaseRegs (b : SampledBases) (nr : ℕ → ℕ) : Prop where
  hSlotIdx : nr 101 = b.slotIdxBase
  hhSlot1 : nr 102 = b.hSlot1Base
  hdegH : nr 103 = b.degHBase
  hheadH : nr 104 = b.headHBase
  hnextH : nr 105 = b.nextHBase
  hprevH : nr 106 = b.prevHBase
  hedgeId : nr 107 = b.edgeIdBase
  hedgeU : nr 108 = b.edgeUBase
  hedgeV : nr 109 = b.edgeVBase
  hhalfIdx : nr 110 = b.halfEdgeIdxBase

def listNext : List ℕ → ℕ → ℕ
  | [], _ => 0
  | [_], _ => 0
  | x :: y :: rest, t => if x = t then y else listNext (y :: rest) t

def listPrev (l : List ℕ) (t : ℕ) : ℕ :=
  listNext l.reverse t

/-- A half-edge `h` belongs to vertex `u` via dense edge `idx ∈ H`. -/
def validHalfFor (G : Graph) (H : List ℕ) (u h : ℕ) : Prop :=
  ∃ idx ∈ H, ∃ _ : idx < G.length,
    (h = 2 * idx + 1 ∧ G[idx].u = u) ∨ (h = 2 * idx + 2 ∧ G[idx].v = u)

/-- Doubly-linked list invariant for a list of positive half-edge identifiers. -/
structure HalfListInv (nm : ℕ → ℕ) (headAddr nextBase prevBase : ℕ) (elems : List ℕ) : Prop where
  nodup : elems.Nodup
  pos : ∀ h ∈ elems, 0 < h
  head_eq : nm headAddr = elems.headD 0
  next_eq : ∀ h ∈ elems, nm (nextBase + h) = listNext elems h
  prev_eq : ∀ h ∈ elems, nm (prevBase + h) = listPrev elems h

/-- Memory invariant for sampled graph `H` (dense edge index list) and its half-edge lists. -/
structure SampledGraphInv (b : SampledBases) (G : Graph) (H : List ℕ) (halves : ℕ → List ℕ)
    (w : ℕ → ℝ) (nm : ℕ → ℕ) (rm : ℕ → ℝ) : Prop where
  validG : ValidGraph b.n G
  gm : G.length ≤ b.m
  nodupH : H.Nodup
  memG : ∀ idx ∈ H, idx < G.length
  len_eq : nm 0 = H.length
  slot_eq : ∀ k (hk : k < H.length), nm (b.slotIdxBase + k) = H[k]
  hSlot1_in : ∀ k (hk : k < H.length), nm (b.hSlot1Base + H[k]) = k + 1
  hSlot1_out : ∀ idx < G.length, idx ∉ H → nm (b.hSlot1Base + idx) = 0
  out_edge : ∀ k (hk : k < H.length),
    let e := G[H[k]]'(memG H[k] (List.getElem_mem hk))
    nm (3 * k + 1) = e.id ∧ nm (3 * k + 2) = e.u ∧ nm (3 * k + 3) = e.v ∧ rm k = w H[k]
  edge_tables : ∀ idx (hi : idx < G.length),
    nm (b.edgeIdBase + idx) = G[idx].id ∧
    nm (b.edgeUBase + idx) = G[idx].u ∧
    nm (b.edgeVBase + idx) = G[idx].v ∧
    nm (b.halfEdgeIdxBase + (2 * idx + 1)) = idx ∧
    nm (b.halfEdgeIdxBase + (2 * idx + 2)) = idx
  deg_eq : ∀ u < b.n, nm (b.degHBase + u) = (halves u).length
  half_inv : ∀ u < b.n, HalfListInv nm (b.headHBase + u) b.nextHBase b.prevHBase (halves u)
  half_spec : ∀ u < b.n, ∀ h, h ∈ halves u ↔ validHalfFor G H u h

def canonicalSampledBases (n m : ℕ) : SampledBases where
  n := n
  m := m
  slotIdxBase := 3 * m + 1
  hSlot1Base := 4 * m + 1
  degHBase := 5 * m + 1
  headHBase := 5 * m + 1 + n
  nextHBase := 5 * m + 1 + 2 * n
  prevHBase := 7 * m + 2 + 2 * n
  edgeIdBase := 9 * m + 3 + 2 * n
  edgeUBase := 10 * m + 3 + 2 * n
  edgeVBase := 11 * m + 3 + 2 * n
  halfEdgeIdxBase := 12 * m + 3 + 2 * n
structure InitDispatchState (n m : ℕ) (G : Graph) (s : InteractionState) : Prop where
  running : s.machine.halted = false
  active : s.done = false
  nreg : s.machine.nr 100 = n
  mreg : s.machine.nr 111 = m
  lenreg : s.machine.nr 112 = G.length
  zero : s.machine.nr 0 = 0
  bases : SampledBaseRegs (canonicalSampledBases n m) s.machine.nr
  graph : SampledGraphInv (canonicalSampledBases n m) G [] (fun _ => []) (fun _ => 0)
    s.machine.nm s.machine.rm
  hist : s.history = ([],[],[])
  live : s.G = G
  msg : s.message = ([],[])
  out : s.outputs = []

end AdaptiveRefresh.Main.RAMImplementation


