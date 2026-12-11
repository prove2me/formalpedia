-- Prove2me | Definitions.hex_76.hex_ec.Def_AdaptiveRefresh_Main_RAMRunInvariants
-- name    : AdaptiveRefresh_Main_RAMRunInvariants
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-11T22:16:12.455354+00:00
-- url     : https://prove2.me/theorems/76ec35f4-51a0-50d6-83d4-1a40d8e1be4b
-- title:
--   State invariants for the coupled sampled RAM run
-- statement:
--   The run records matching graph states, the tape cursor, emitted snapshots and the work charged to each repair.

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay
import Definitions.hex_3c.hex_ad.Def_AdaptiveRefresh_Main_RAMGapSampling

open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation
/-- Positive leaves in the stable order of an implicit binary tree. Leaf
addresses retain their order as intervening leaves are deleted. -/
def activeTreeLeaves (alive : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, node => if alive node then [node] else []
  | depth + 1, node => activeTreeLeaves alive depth (2 * node) ++
      activeTreeLeaves alive depth (2 * node + 1)
/-- The real counts in the order-statistic tree are exact natural counts. -/
def ValidActiveTree (mem : ℕ → ℝ) (base : ℕ) (alive : ℕ → Bool) : ℕ → ℕ → Prop
  | 0, node => mem (base + node) = (activeTreeLeaves alive 0 node).length
  | depth + 1, node =>
    mem (base + node) = (activeTreeLeaves alive (depth + 1) node).length ∧
      ValidActiveTree mem base alive depth (2 * node) ∧
      ValidActiveTree mem base alive depth (2 * node + 1)
end AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation
/-- The nodes visited by an update, starting at its leaf and ending at the root. -/
def heapUpdatePath (node : ℕ) : List ℕ :=
  if node = 0 then [] else node :: heapUpdatePath (node / 2)
termination_by node
decreasing_by omega
end AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation
def vertexTreeBase (arena d u : ℕ) := arena+u*(2^d*2)
/-- Each vertex has a rank tree in its reserved interval. Parent links
are required only along paths to active leaves. -/
structure IncidentForestInv (n arena d : ℕ) (alive : ℕ → ℕ → Bool)
    (nm : ℕ → ℕ) (rm : ℕ → ℝ) : Prop where
  tree : ∀ u < n, ValidActiveTree rm (vertexTreeBase arena d u) (alive u) d 1
  parents : ∀ u < n, ∀ leaf, 2^d ≤ leaf → leaf < 2^d*2 → alive u leaf = true →
    ∀ x ∈ heapUpdatePath leaf, nm (vertexTreeBase arena d u+x) = x/2
end AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation
/-- Coordinate convention shared by forest construction and deletions. -/
def incidentForestMask (G : Graph) (d : ℕ) (live : ℕ → Bool) (v leaf : ℕ) : Bool :=
  let i := leaf-2^d
  let e := G.getD i ⟨0,0,0,0⟩
  decide (2^d ≤ leaf ∧ i < G.length) && (live i && decide (e.u = v ∨ e.v = v))
end AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation
/-- The same tie rule serves the degree tree when leaves contain 0/1
indicators. A strict violation at a vertex has score one. -/
noncomputable def degreeViolationScore {n : ℕ} (s : RefreshState n) (η Δ : ℝ) (u : Fin n) : ℝ :=
  if η*Δ/2 < |degree n s.H u - degree n s.live u| then 1 else 0
end AdaptiveRefresh.Main.RAMImplementation

open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation
/-- Exact value stored at node `node` of a width-`width` max-heap over `Fin n`.
Dummy leaves (`n ≤ node - width`) store `-1` so any nonnegative active score beats them. -/
noncomputable def heapNodeVal (n width : ℕ) (score : Fin n → ℝ) (node : ℕ) : ℝ :=
  if h0 : node = 0 ∨ 2 * width ≤ node then 0
  else if hl : width ≤ node then
    let v := node - width
    if hv : v < n then score ⟨v, hv⟩ else -1
  else
    max (heapNodeVal n width score (2 * node)) (heapNodeVal n width score (2 * node + 1))
termination_by 2 * width - node
decreasing_by all_goals omega
/-- Exact winning vertex ID stored at node `node` of a width-`width` max-heap over `Fin n`. -/
noncomputable def heapNodeWin (n width : ℕ) (score : Fin n → ℝ) (node : ℕ) : ℕ :=
  if h0 : node = 0 ∨ 2 * width ≤ node then 0
  else if hl : width ≤ node then
    let v := node - width
    if hv : v < n then v else 0
  else
    if heapNodeVal n width score (2 * node + 1) ≤ heapNodeVal n width score (2 * node)
    then heapNodeWin n width score (2 * node)
    else heapNodeWin n width score (2 * node + 1)
termination_by 2 * width - node
decreasing_by all_goals omega
/-- Full array invariant for a width-`width` complete binary max-heap rooted at `base + 1`. -/
def MaxHeapInv (n width base : ℕ) (score : Fin n → ℝ) (nm : ℕ → ℕ) (rm : ℕ → ℝ) : Prop :=
  ∀ j < 2 * width, rm (base + j) = heapNodeVal n width score j ∧
    nm (base + j) = heapNodeWin n width score j
end AdaptiveRefresh.Main.RAMImplementation

open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation
/-- Persistent RAM invariant at the main loop header (`pc = 532`), excluding the degree heap score. -/
structure SampledLoopCore (K n m T : ℕ) (η : ℝ) (G : Graph) (s : InteractionState)
    (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) : Prop where
  pc_eq : s.machine.pc = 532
  halted_eq : s.machine.halted = false
  done_eq : s.done = false
  inv : SampledGraphInv (canonicalSampledBases n m) G H halves w s.machine.nm s.machine.rm
  weights : ∀ j ∈ H, w j = (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹
  bases : SampledBaseRegs (canonicalSampledBases n m) s.machine.nr
  ro_eq : readOutput s.machine = ref.H
  live_eq : s.G = ref.live
  live_sub : ref.live = ((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩)
  liveBool_hi : ∀ j, G.length ≤ j → liveBool j = false
  liveBool_spec : ∀ j (hj : j < G.length), liveBool j = true ↔ G[j] ∈ ref.live
  pending_empty : ref.pending = []
  stopped_false : ref.stopped = false
  est_nonneg : ∀ v : Fin n, 0 ≤ ref.estimated v
  dir_le : s.machine.nr 119 = (canonicalSampledBases n m).halfEdgeIdxBase + 2 * m + n + 1 ∧
    s.machine.nr 119 ≤ s.machine.nr 151
  dir_map : ∀ j (hj : j < G.length),
    s.machine.nm (s.machine.nr 119 + G[j].id) = j + 1 ∧
    s.machine.nr 119 + G[j].id < s.machine.nr 151
  table_eq : s.machine.nr 120 = s.machine.nr 151
  nr0 : s.machine.nr 0 = 0
  nr100 : s.machine.nr 100 = n
  nr111 : s.machine.nr 111 = m
  nr112 : s.machine.nr 112 = G.length
  nr113 : s.machine.nr 113 = 2 ^ ((max 2 m).log2 + 1)
  nr114 : s.machine.nr 114 = (max 2 m).log2 + 1
  nr117 : s.machine.nr 117 = s.machine.nr 151 + n
  nr118 : s.machine.nr 118 = s.machine.nr 151 + n + 2 * 2 ^ ((max 2 m).log2 + 1) + m
  nr121 : s.machine.nr 121 = s.machine.nr 151 + n + 2 * 2 ^ ((max 2 m).log2 + 1)
  nr122 : s.machine.nr 122 = s.machine.nr 151 + n + 2 * 2 ^ ((max 2 m).log2 + 1)
  nr133 : s.machine.nr 133 = 1
  nr134 : s.machine.nr 134 = 2 * 2 ^ ((max 2 m).log2 + 1)
  nr135 : s.machine.nr 135 = s.machine.nr 151 + n + 2 * 2 ^ ((max 2 m).log2 + 1) + m +
    2 * 2 ^ ((max 2 m).log2 + 1) + n * (2 * 2 ^ ((max 2 m).log2 + 1))
  nr136 : s.machine.nr 136 = s.machine.nr 135 + 2 * 2 ^ ((max 2 m).log2 + 1)
  nr137 : s.machine.nr 137 = s.machine.nr 136 + 2 * 2 ^ ((max 2 m).log2 + 1)
  nr138 : s.machine.nr 138 = s.machine.nr 137 + (2 * m + 2)
  nr139 : s.machine.nr 139 = s.machine.nr 138 + (m + 2)
  nr140 : s.machine.nr 140 = s.machine.nr 135 + 1
  nr141 : s.machine.nr 141 = s.machine.nr 136 + 1
  nr153 : s.machine.nr 153 = s.machine.nr 151 + n + 2 * 2 ^ ((max 2 m).log2 + 1) + m +
    2 * 2 ^ ((max 2 m).log2 + 1)
  nr156 : s.machine.nr 156 = s.machine.nr 135
  rr20 : s.machine.rr 20 = (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹
  rr131 : s.machine.rr 131 = budgetSamplingRate K m η (initialMaxDegree n G)
  rr140 : s.machine.rr 140 = 8 * initialMaxDegree n G
  rr141 : s.machine.rr 141 = η * initialMaxDegree n G / 2
  table_ptrs : ∀ j < n, s.machine.nm (s.machine.nr 151 + j) =
    vertexTreeBase (s.machine.nr 153) ((max 2 m).log2 + 1) j
  links_ok : ∀ x < 2 ^ ((max 2 m).log2 + 1) * 2, s.machine.nm (s.machine.nr 118 + x) = x / 2
  leaves_ok : ∀ j < G.length,
    s.machine.nm (s.machine.nr 117 + (2 ^ ((max 2 m).log2 + 1) + j)) = j ∧
    s.machine.nm (s.machine.nr 121 + j) = 2 ^ ((max 2 m).log2 + 1) + j
  forest_inv : IncidentForestInv n (s.machine.nr 153) ((max 2 m).log2 + 1)
    (incidentForestMask G ((max 2 m).log2 + 1) liveBool) s.machine.nm s.machine.rm
  counter_heap : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 135) ref.estimated
    s.machine.nm s.machine.rm
/-- Complete persistent RAM invariant at the main loop header (`pc = 532`). -/
structure SampledLoopInv (K n m T : ℕ) (η : ℝ) (G : Graph) (s : InteractionState)
    (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) extends
    SampledLoopCore K n m T η G s H halves w liveBool ref where
  degree_heap : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136)
    (degreeViolationScore ref η (initialMaxDegree n G)) s.machine.nm s.machine.rm
end AdaptiveRefresh.Main.RAMImplementation

open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation
/-- The analytical state can use a different packed ordering of sampled edges.
The order of live edges is shared, since it determines the rank of a draw. -/
structure HeaderMatches {n : ℕ} (model actual : RefreshState n) : Prop where
  live : model.live = actual.live
  sampled : model.H.Perm actual.H
  counters : model.estimated = actual.estimated
  deletions : model.deletions = actual.deletions
end AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation
open scoped Classical
/-- No earlier clock tick is a query at this draw count. -/
def FreshQueryCount (P : OnlineProgram) (run : ℕ → InteractionState) (k d : ℕ) : Prop :=
  ∀ j < k, ¬awaitsRAMQuery P (run j) d
end AdaptiveRefresh.Main.RAMImplementation

open MeasureTheory
namespace AdaptiveRefresh.Main.RAMImplementation
structure CoupledInput where
  K : ℕ
  n : ℕ
  m : ℕ
  T : ℕ
  η : ℝ
  G : Graph
  S : Strategy
  raw : ℕ → ℝ
namespace CoupledInput
variable (e : CoupledInput)
noncomputable abbrev P := sampledRefreshProgram e.K
noncomputable abbrev Δ := initialMaxDegree e.n e.G
noncomputable abbrev p := budgetSamplingRate e.K e.m e.η e.Δ
noncomputable abbrev q := 1-e.p
abbrev horizon := 8*(e.G.length+1)^2
abbrev N := e.horizon+e.G.length+2
noncomputable abbrev mode := sampledRAMMode e.K e.n e.m e.T e.η e.G e.S
noncomputable abbrev ram := adaptiveTapeCoupling e.q e.mode (fun xs y => xs++[y]) e.N [] e.raw
noncomputable abbrev cur (d : ℕ) := referenceCursor e.q e.mode (fun xs y => xs++[y]) d [] e.raw
noncomputable abbrev strategy := sampledReplayStrategy e.K e.n e.m e.T e.N e.η e.q e.G e.S
noncomputable abbrev actual := budgetRefreshRun e.K e.m e.n e.G e.η e.T false e.strategy e.raw
noncomputable abbrev run := interaction e.P e.n e.m 0 e.T e.η e.G true e.S e.ram
structure Valid : Prop where
  Kpos : 1 ≤ e.K
  graph : ValidGraph e.n e.G
  capacity : e.G.length ≤ e.m
  weights : ∀ a ∈ e.G, a.weight = 1
  ηpos : 0 < e.η
  dense : e.n < e.G.length
  sampled : e.p ≠ 1
  qpos : 0 < e.q
  qsmall : e.q < 1
  rawUnit : ∀ j, e.raw j ∈ Set.Ico (0:ℝ) 1
  ramUnit : ∀ j, e.ram j ∈ Set.Ico (0:ℝ) 1
structure Node where
  clock : ℕ
  index : ℕ
  model : RefreshState e.n
  H : List ℕ
  halves : ℕ → List ℕ
  weights : ℕ → ℝ
  live : ℕ → Bool
namespace Node
variable {e} (a : Node e)
noncomputable abbrev s := e.run a.clock
noncomputable abbrev r := e.actual a.index
noncomputable abbrev draws := a.s.history.2.2.length
end Node
structure Aligned (a : Node e) : Prop where
  inv : SampledLoopInv e.K e.n e.m e.T e.η e.G a.s a.H a.halves a.weights a.live a.model
  liveEdges : ∀ j ∈ a.H, e.G.getD j ⟨0,0,0,0⟩ ∈ a.model.live
  alignedFields : HeaderMatches a.model a.r
  pending : a.r.pending = []
  active : a.r.stopped = false
  outputs : a.s.outputs.length = a.model.deletions
  cursor : e.cur a.draws = a.index
  fresh : FreshQueryCount e.P e.run a.clock a.draws
/-- Bounds and edge movements for one actual repair. The optional emitted
snapshot occurs before the repair when a deletion triggered it. -/
structure RepairRecord (a b : Node e) where
  vertex : Fin e.n
  remaining : List ℕ
  added : List ℕ
  newEdges : b.H.Perm (remaining++added)
  removed : remaining.Perm (a.H.filter fun j =>
    let edge := e.G.getD j ⟨0,0,0,0⟩
    edge.u ≠ vertex.val ∧ edge.v ≠ vertex.val)
  blockLength : ℕ
  length_le : (blockLength : ℝ) ≤ e.Δ
  sampled : added.length = (gapSelect e.q e.ram (a.draws+1) 0 blockLength).length
  repairs : b.r.refreshes = a.r.refreshes+1
  progress : a.index < b.index
  cost : b.s.work ≤ a.s.work + 1000*((max 2 e.m).log2+3)^2 *
    (1+(a.halves vertex.val).length+added.length)
end CoupledInput
end AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput
structure YieldInfo {e : CoupledInput} (a : e.Node) (o : Snapshot) : Prop where
  live : o.G = a.model.live
  sampled : o.H = a.model.H
  lower : a.s.work ≤ o.work
  upper : o.work ≤ a.s.work+9
  complete : Completed e.η e.Δ false a.r
end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput
/-- Each transition records the actual emitted snapshot (if any) and its repair
charge. Induction over this run therefore covers every output prefix. -/
inductive RunPath {e : CoupledInput} (f : e.Node) : e.Node → Prop where
  | initial (h : e.Aligned f) : RunPath f f
  | quiet {a b} (prior : RunPath f a) (hb : e.Aligned b) (r : e.RepairRecord a b)
      (outputs : b.s.outputs = a.s.outputs) : RunPath f b
  | emit {a b} (prior : RunPath f a) (hb : e.Aligned b) (o : Snapshot) (hy : YieldInfo a o)
      (r : e.RepairRecord a b) (outputs : b.s.outputs = a.s.outputs++[o]) : RunPath f b
end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput
variable {e : CoupledInput}
def workFactor (e : CoupledInput) := 1000*((max 2 e.m).log2+3)^2
def touches (e : CoupledInput) (U : List (Fin e.n)) (j : ℕ) : Bool :=
  U.any fun u => let z := e.G.getD j ⟨0,0,0,0⟩; z.u = u.val ∨ z.v = u.val
def potential (a : e.Node) (U : List (Fin e.n)) := (a.H.filter (touches e U)).length
structure PrefixWork (M : ℕ) (first last : e.Node) where
  vertices : List (Fin e.n)
  count : first.r.refreshes+vertices.length = last.r.refreshes
  balance : ∀ U : List (Fin e.n), (∀ u ∈ vertices, u ∈ U) →
    last.s.work + e.workFactor * potential last U ≤
    first.s.work + e.workFactor * (potential first U + vertices.length*(1+2*M))
end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput
variable {e : CoupledInput} {f a : e.Node}
def SamplerBound (e : CoupledInput) (M : ℕ) := ∀ {x y : e.Node}, e.Aligned x →
  (r : e.RepairRecord x y) → r.added.length ≤ M
end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

open MeasureTheory
namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput
noncomputable def sampleLimit (K m : ℕ) (η Δ c : ℝ) : ℕ :=
  ⌈2 * budgetSamplingRate K m η Δ * Δ⌉₊ + (⌈c⌉₊+8)*((max 2 m).log2+1)
end AdaptiveRefresh.Main.RAMImplementation.CoupledInput


