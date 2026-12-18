-- Prove2me | Definitions.hex_9f.hex_3d.Def_DynApproxIdx_Main_PrivateServiceAssembly
-- name    : DynApproxIdx_Main_PrivateServiceAssembly
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T01:20:49.628482+00:00
-- url     : https://prove2.me/theorems/9f3d910f-9dc2-52cd-b153-480d552ec666
-- title:
--   Private index fragments with live paired strings and anchor transcripts
-- statement:
--   A Table stores identifiers at parse levels, their text cuts and reversed left and forward right fragments. A Patch erases, inserts and transports identifiers. A nonempty list of split and level calls generates a Batch of actual rectangle hits, with side thresholds tied to static prefix matching. Locality requires near-hit ownership and coverage of isolated-right occurrences. Observed specifies seed windows, extended block enumeration and the standard AnchorTrace output, with separate allowances for rectangle work and output-dependent recovery. Construction describes the native programs and private memory invariant needed to produce these observations.
-- source:
--   Derived implementation obligation for DynApproxIdx.Main.private_index_service, combining IndexEntry with the paired errata and anchored recovery constructions of Dynamic Approximate Text Indexing, Sections 7–9.

import Definitions.hex_2a.hex_ca.Def_DynApproxIdx_Main_DynamicPairedErrataReduction
import Definitions.hex_2a.hex_87.Def_DynApproxIdx_Main_NativeDyadicScheduler
import Definitions.hex_19.hex_46.Def_DynApproxIdx_Main_RangeTreeLiveCalls
import Definitions.hex_33.hex_db.Def_DynApproxIdx_Main_StaticErrataOracleIndex
import Definitions.hex_83.hex_25.Def_DynApproxIdx_Main_IndexEntry

namespace DynApproxIdx.Main.PrivateServiceAssembly
section
open DynApproxIdx.Main
open DynApproxIdx.Main.ErrataRebuild
open DynApproxIdx.Main.DelayedDyadicCover
open DynApproxIdx.Main.PairedStaticRectangles


inductive Published : Set ℕ → Set ℕ → Prop where
  | tiny (S : Set ℕ) (small : S.Subsingleton) : Published S S
  | mature  {Builder : Type}
    (advance : Builder → Builder) (finished : Builder → Prop)
    (stable : ∀ s, finished s → finished (advance s)) (output : Builder → Set ℕ)
    (quota : ℕ) (start : Builder) (members : Finset ℕ) (b : Block)
    (left right : Ranks) (history : List Action)
    (chosen : b ∈ cover (ticks history)) (positiveLevel : b.1 ≠ 0)
    (fits : members.card ≤ size b.1)
    (work : ∃ w ≤ quota * size b.1, finished (advance^[w] start))
    (constructed : ∀ s, finished s →
      output s = livePoints (points members.toList left right) (members : Set ℕ))
    (legalReplay : Valid (replayStart members b history) (replayActions members b history))
    (legalLater : Valid
      (run (replayStart members b history) (replayActions members b history))
      (directAfterReplay members b history)) :
    Published
      (let pts := points members.toList left right
       let initial := replayStart members b history
       let during := replayActions members b history
       let later := directAfterReplay members b history
       let ops := pointOpLog pts initial during ++ pointOpLog pts (run initial during) later
       ops.foldl (fun S o => o.apply S) (output (buildDuring advance quota start (phaseActions b 1 history))))
      (livePoints (points members.toList left right) ((members \ erased history : Finset ℕ) : Set ℕ))
end
section
open DynApproxIdx.Main DynApproxIdx.Main.DynamicPairedQuery
open DynApproxIdx.Main.PairedStaticRectangles (Interval points livePoints)
open DynApproxIdx.Main.DelayedDyadicCover (liveCatalogs)


/-- A live identifier belongs to one parse level. Its payload consists of a
reversed left fragment ending at cut and a right fragment beginning there. -/
structure Table where
  live : Finset ℕ
  level : ℕ → ℕ
  lo : ℕ → ℕ
  cut : ℕ → ℕ
  hi : ℕ → ℕ
  words : ℕ → List ℕ × List ℕ

def Table.pair (D : Table) (T : List ℕ) (i : ℕ) :=
  ((PMEdits.Main.frag T (D.lo i) (D.cut i)).reverse,
   PMEdits.Main.frag T (D.cut i) (D.hi i))

def Table.bounds (D : Table) (T : List ℕ) (i : ℕ) :=
  D.lo i ≤ D.cut i ∧ D.cut i ≤ D.hi i ∧ D.hi i ≤ T.length

def Table.valid (D : Table) (T : List ℕ) :=
  ∀ i ∈ D.live, D.bounds T i ∧ D.words i = D.pair T i

/-- Updates charge explicit deletions and insertions. Survivors can move but
their two spelled fragments remain the same. -/
structure Patch (D E : Table) (T U : List ℕ) (erase add : Finset ℕ) : Prop where
  subset : erase ⊆ D.live
  fresh : Disjoint add (D.live \ erase)
  domain : E.live = (D.live \ erase) ∪ add
  retained : ∀ i ∈ D.live \ erase, E.bounds U i ∧ E.level i = D.level i ∧
    E.words i = D.words i ∧ D.pair T i = E.pair U i
  inserted : ∀ i ∈ add, E.bounds U i ∧ E.words i = E.pair U i

abbrev Job := ℕ × ℕ

structure Plan where
  slots : ℕ
  levels : ℕ
  split : ℕ → ℕ
  calls : List Job
  active : calls ≠ []
  unique : calls.Nodup
  valid : ∀ j ∈ calls, j.1 < slots ∧ j.2 < levels

def Table.atLevel (D : Table) (j : Job) := D.live.filter (fun id => D.level id = j.2)

def Table.record (D : Table) (j : Job) (id : ℕ) : SplitRecord := (j.1,j.2,D.cut id)

def MatchPair (κ : QKind) (P : List ℕ) (p k : ℕ) (words : List ℕ × List ℕ) : Prop :=
  ∃ i ≤ k, StaticErrataOracleIndex.prefixMatches (ShortWindow.canEdit κ) i (P.take p).reverse words.1 ∧
    StaticErrataOracleIndex.prefixMatches (ShortWindow.canEdit κ) (k-i) (P.drop p) words.2

def Eligible (D : Table) (T P : List ℕ) (κ : QKind) (k : ℕ) (q : Plan)
    (jobs : List Job) (r : SplitRecord) : Prop :=
  ∃ j ∈ jobs, ∃ id ∈ D.atLevel j, D.record j id = r ∧
    MatchPair κ P (q.split j.1) k (D.pair T id)

/-- Slot and level are part of the result, so different splits cannot be
accidentally identified by deduplicating bare text positions. -/
inductive Batch (D : Table) (P : List ℕ) (κ : QKind) (k : ℕ) (q : Plan) :
    List Job → Finset SplitRecord → ℕ → ℕ → Prop where
  | nil : Batch D P κ k q [] ∅ 0 0
  | more {j : Job} {jobs : List Job}
    {n d rect unit : ℕ} {ordinal : ℕ → ℕ}
    {catalog : Finset ℕ → StaticShard}
    {report : ℕ → Finset ℕ → Interval → Interval → List ℕ}
    {left right queryL queryR rangeL rangeR multL multR : ℕ → ℕ}
    (sides : ∀ id ∈ D.atLevel j, ∀ i ≤ k,
      (left id ≤ i ↔ StaticErrataOracleIndex.prefixMatches (ShortWindow.canEdit κ) i
        (P.take (q.split j.1)).reverse (D.words id).1) ∧
      (right id ≤ i ↔ StaticErrataOracleIndex.prefixMatches (ShortWindow.canEdit κ) i
        (P.drop (q.split j.1)) (D.words id).2))
    (inserted : ∀ id ∈ D.atLevel j, ordinal id < n)
    (hshards : ∀ b ∈ liveCatalogs n (D.atLevel j) ordinal,
      (catalog b).ids.Nodup ∧ (∀ id ∈ b, id ∈ (catalog b).ids) ∧
      SideContract (catalog b).ids k (catalog b).left left queryL rangeL multL ∧
      SideContract (catalog b).ids k (catalog b).right right queryR rangeR multR)
    (hd : ∀ i ≤ k, multL i * multR (k-i) ≤ d)
    (physical : ℕ → Finset ℕ → Set ℕ)
    (ready : ∀ i ≤ k, ∀ b ∈ liveCatalogs n (D.atLevel j) ordinal,
      let sh := catalog b
      Published (physical i b) (livePoints (points sh.ids (sh.left.ranks i) (sh.right.ranks (k-i))) (b : Set ℕ)))
    (horacle : ∀ i ≤ k, ∀ b ∈ liveCatalogs n (D.atLevel j) ordinal,
      let sh := catalog b
      let pts := points sh.ids (sh.left.ranks i) (sh.right.ranks (k-i))
      ∀ l ∈ sh.left.ranges i, ∀ r ∈ sh.right.ranges (k-i), (report i b l r).Nodup ∧
        ∀ j, j ∈ report i b l r ↔ j ∈ inRect pts
          (physical i b) l.1 l.2 r.1 r.2)
    {xs : Finset SplitRecord} {a z : ℕ} (tail : Batch D P κ k q jobs xs a z) :
    Batch D P κ k q (j::jobs) (((raw (liveCatalogs n (D.atLevel j) ordinal) k (crossedOracleOutput catalog report k)).dedup.toFinset.image (D.record j)) ∪ xs)
      (let catalogs := liveCatalogs n (D.atLevel j) ordinal
       let actualCost := fun i b =>
         let sh := catalog b
         sh.left.lookup i + sh.right.lookup (k-i) +
           rect * ((sh.left.ranges i).length * (sh.right.ranges (k-i)).length) +
           unit * (crossedOracleOutput catalog report k i b).length
       ((List.range (k+1)).map (fun i => (catalogs.map (actualCost i)).sum)).sum + a)
      ((3*Nat.clog 2 (n+1)+2)*((List.range (k+1)).map
          (budgetHead queryL queryR rangeL rangeR rect k)).sum +
          unit*((k+1)*d*((D.atLevel j).filter (fun id => left id + right id ≤ k)).card) + z)

noncomputable def near (T P : List ℕ) (κ : QKind) (k : ℕ) (q : Plan) (r : SplitRecord) :=
  windowStarts k P T κ (r.2.2 - (q.split r.1 + k))
    (min T.length (r.2.2 + P.length + 2*k - q.split r.1))

noncomputable def trace (T P : List ℕ) (κ : QKind) (k : ℕ) (q : Plan)
    (records : Finset SplitRecord) (owner : SplitRecord → ℕ) : AnchorTrace :=
  ⟨q.slots,q.levels,q.split,records,owner,near T P κ k q,extendedStarts k P T κ⟩

/-- Local obligations in terms of matches against text fragments alone.
There is no reference here to the machine's actual report or final output. -/
structure Locality (D : Table) (T P : List ℕ) (κ : QKind) (k : ℕ) (q : Plan)
    (owner : SplitRecord → ℕ) (A : Finset ℕ) : Prop where
  splits : ∀ j ∈ q.calls, q.split j.1 ≤ P.length
  assign : ∀ r, Eligible D T P κ k q q.calls r →
    owner r ∈ near T P κ k q r ∧ owner r + q.split r.1 ≤ r.2.2 + k ∧
    r.2.2 ≤ owner r + q.split r.1 + k ∧ (near T P κ k q r).card ≤ 4*k+1
  isolated : ∀ a ∈ A, (∀ b ∈ A, a < b → a + P.length ≤ b) →
    ∃ r, Eligible D T P κ k q q.calls r ∧ a ∈ near T P κ k q r
/-- One-occurrence searches may stop at the first successful hit. Their full
batch is a ghost transcript, so their budget is independent of output size. -/
def Observed (D : Table) (T P : List ℕ) (κ : QKind) (k : ℕ) (out : List ℕ)
    (time B : ℝ) (bad : Prop) : Prop :=
  ∃ (q : Plan) (records : Finset SplitRecord) (owner : SplitRecord → ℕ)
    (paid limit : ℕ) (base rate : ℝ),
    let a := trace T P κ k q records owner
    let A := occurrenceStarts k P T κ
    k < P.length ∧ Batch D P κ k q q.calls records paid limit ∧
    Locality D T P κ k q owner A ∧ TraceOutput T.length P.length κ a out ∧
    (¬bad → if reportingKind κ then
      0 ≤ base ∧ 0 ≤ rate ∧ time ≤ base + paid + rate * a.work T.length P.length ∧
        base + limit + rate * ((a.fanout k : ℝ) * A.card) ≤ B
      else time ≤ B)

def Evidence (D E : Table) (T U : List ℕ) (o : Op) (k : ℕ) (out : List ℕ)
    (time B : ℝ) (bad : Prop) : Prop :=
  match o with
  | .qry κ P => E = D ∧ U = T ∧ Observed D T P κ k out time B bad
  | _ => ∃ (erase add : Finset ℕ) (base rate : ℝ), U = o.apply T ∧
    Patch D E T U erase add ∧ (¬bad → 0 ≤ base ∧ 1 ≤ rate ∧ time ≤ base + rate * (erase.card + add.card : ℕ) ∧
      base + rate * (erase.card + add.card : ℕ) ≤ B)
end
section
open DynApproxIdx.Main.PairedResources

def AggregateBounds : Prop := ∀ 
    {N k homes : ℕ} {c L U book emit ingress : ℝ} {edit : Bool}
    (data : StaticProfile)
    (completed : ℕ → Finset ℕ) (used : ℕ → ℕ → ℝ) (pending : ℕ → ℝ)
    (ticks : ℕ → ℕ) (work : ℕ → ℝ) (hits reported : ℕ → ℕ)
    (hN : 0 < N) (hL : L = Real.logb 2 (max 2 N : ℝ)) (hU : 1 ≤ U)
    (cap : (k : ℝ) ≤ c*L)
    (staticBuild : ∀ i ≤ k, data.build i ≤ U*F c L i)
    (staticSpace : ∀ i ≤ k, data.storage i ≤ U*F c L i)
    (staticQuery : ∀ i ≤ k, data.query i ≤ U*F c L i)
    (copiesNonneg : ∀ i ≤ k, 0 ≤ data.copies i)
    (rangesNonneg : ∀ i ≤ k, 0 ≤ data.ranges i)
    (copies : ∀ i ≤ k, data.copies i ≤ U*F c L i)
    (ranges : ∀ i ≤ k, data.ranges i ≤ U*F c L i)
    (pointBuild : 0 ≤ data.buildPoint ∧ data.buildPoint ≤ U)
    (pointSpace : 0 ≤ data.storePoint ∧ data.storePoint ≤ U)
    (pointDelete : 0 ≤ data.erasePoint ∧ data.erasePoint ≤ U)
    (rectangle : 0 ≤ data.testRectangle ∧ data.testRectangle ≤ U)
    (count : ∀ j < levels N, (completed j).card ≤ 5)
    (stored : ∀ j < levels N, ∀ b ∈ completed j, used j b ≤ (blockLength j : ℝ)*spaceCharge data k)
    (unfinished : ∀ j < levels N, pending j ≤ (blockLength j : ℝ)*spaceCharge data k)
    (build : ∀ j < levels N, (ticks j : ℝ) ≤ (blockLength j : ℝ)*buildCharge data k)
    (bookkeeping : book ≤ U)
    (emitNonneg : 0 ≤ emit) (nhomes : homes ≤ 5*levels N+1)
    (multiplicity : ∀ b < homes, reported b ≤ (k+1)*duplicates edit k*hits b)
    (query : ∀ b < homes, work b ≤ PairedResources.queryCharge data k + emit*reported b),
    let G := F (2*c) L k
    (∑ j ∈ Finset.range (levels N), ((∑ b ∈ completed j, used j b) + pending j)) ≤ 36*(N : ℝ)*U^3*G ∧
      (∑ j ∈ Finset.range (levels N), (((ticks j / blockLength j + 1 : ℕ) : ℝ) + deleteCharge data k + book)) ≤
        12*L*U^3*G ∧
      (∑ _j ∈ Finset.range (levels N), (deleteCharge data k+book)) ≤ 4*L*U^3*G ∧
      ingress + (∑ b ∈ Finset.range homes, work b) ≤
        ingress + 33*L*U^3*G + emit*((k+1)*duplicates edit k : ℕ)*(∑ b ∈ Finset.range homes, hits b : ℕ)
end
section
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicScheduler
open DynApproxIdx.Main.DelayedDyadicCover (Block building replaying phaseSlots startRank phaseStart residentOrdinals cover)
open DynApproxIdx.Main.ErrataRebuild (Action Invariant target)
open DynApproxIdx.Main.PairedStaticRectangles (Point livePoints pointIDs pointOpLog)

def Need_native_range_tree_build_fragment : Prop :=
    DynApproxIdx.Main.RangeTree.LiveCalls.BuildSpec

def Need_native_range_tree_erase_report_fragments : Prop :=
    DynApproxIdx.Main.RangeTree.LiveCalls.EraseSpec ∧ DynApproxIdx.Main.RangeTree.LiveCalls.ReportSpec

def Need_native_range_tree_first_witness_fragment : Prop :=
    DynApproxIdx.Main.RangeTree.LiveCalls.FirstSpec

def Need_native_dyadic_apply_point_deletes : Prop :=
    ∃ (frag : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n head fuel virtualLimit addressBound : ℕ}
        (b : Block) (pts : List Point) (locations : List (ℕ × ℕ)) (state : ErrataRebuild.State)
        (a : Action) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 →
      RangeTree.RAM.eraseProgram.length + 1 < 2^w →
      (match a with
        | .insertionTick => replaying b n
        | .erase id => phaseStart b 2 ≤ n ∧ b.2 ∈ residentOrdinals n b.1 ∧ id ∈ state.reference
        | .idle => False) →
      Invariant state →
      s.pc = pc → RangeTree.RAM.At P pc (frag.code pc) →
      args s [slot b, (editCode a).1, (editCode a).2] →
      owner s b → queued s b head state.pending →
      payloadLog s b locations →
      rangeState s b pts (livePoints pts (state.physical : Set ℕ)) →
      EraseKernel w fuel virtualLimit pts →
      (∀ j ≥ virtualLimit, data s (slot b) j = 0) →
      addressFits w (slot b) addressBound → 8 < addressBound →
      head + state.pending.length < addressBound →
      (∀ j < virtualLimit, j < addressBound ∧ Nat.pair 1 j < addressBound) →
      (∀ id, target state a = some id → id < addressBound ∧ pointList s b pts id ∧
        ∀ j < (pointIDs pts id).length, Nat.pair id j < addressBound) →
      let count := (target state a).elim 0 (fun id => (pointIDs pts id).length)
      let state' := ErrataRebuild.step state a
      let head' := head + (state.pending.length - state'.pending.length)
      let ops := pointOpLog pts state [a]
      2 * (locations.length + count * fuel) + 1 < addressBound →
      FragmentRunWith P ω s (pc + frag.size) (slot b) (C * (1 + count * (fuel+1))) fun cost z =>
        owner z b ∧ queued z b head' state'.pending ∧
        RRValidFrom (livePoints pts (state.physical : Set ℕ)) ops ∧
        PointTrace P ω s b pts (livePoints pts (state.physical : Set ℕ)) ops cost ∧
        rangeState z b pts
          (ops.foldl (fun S op => op.apply S) (livePoints pts (state.physical : Set ℕ))) ∧
        rangeState z b pts (livePoints pts (state'.physical : Set ℕ)) ∧
        (∀ i, i ≠ 4 → i ≠ 5 → i ≠ 7 → z.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
        (∀ f i, 2 ≤ f → f ≤ 4 → z.mem (addr (slot b) f i) = s.mem (addr (slot b) f i)) ∧
        ∃ locations', payloadLog z b locations' ∧ locations'.take locations.length = locations ∧
          locations'.length ≤ locations.length + count * fuel

def Need_native_dyadic_current_singleton : Prop :=
    ∃ (install markDead release : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc addressBound : ℕ} (n ord id : ℕ) (P : Program)
        (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → addressFits w (slot (0,ord)) addressBound → 9 < addressBound →
      ord + 1 < 2^w → id < 2^w → s.pc = pc →
      (ord = n → free s (0,ord) → args s [slot (0,ord), ord, id] →
        RangeTree.RAM.At P pc (install.code pc) →
        FragmentRun P ω s (pc + install.size) (slot (0,ord)) C fun z =>
          singleton z ord id true ∧
          ∀ f i, (f,i) ∉ ([(0,0),(0,8),(0,9)] : List (ℕ × ℕ)) →
            z.mem (addr (slot (0,ord)) f i) = s.mem (addr (slot (0,ord)) f i)) ∧
      ((0,ord) ∈ cover n → singleton s ord id true → args s [slot (0,ord)] →
        RangeTree.RAM.At P pc (markDead.code pc) →
        FragmentRun P ω s (pc + markDead.size) (slot (0,ord)) C fun z =>
          singleton z ord id false ∧
          ∀ f i, (f,i) ≠ (0,9) →
            z.mem (addr (slot (0,ord)) f i) = s.mem (addr (slot (0,ord)) f i)) ∧
      (ord < startRank n 0 → (singleton s ord id true ∨ singleton s ord id false) →
        (∀ f ≤ 7, ∀ i, (f,i) ∉ ([(0,0),(0,8),(0,9)] : List (ℕ × ℕ)) →
          s.mem (addr (slot (0,ord)) f i) = 0) →
        args s [slot (0,ord)] → RangeTree.RAM.At P pc (release.code pc) →
        FragmentRun P ω s (pc + release.size) (slot (0,ord)) C fun z => free z (0,ord))

def Need_native_dyadic_reclaim_slot_slice : Prop :=
    ∃ (frag : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n done quota addressBound : ℕ}
        (b : Block) (locations : List (ℕ × ℕ))
        (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 → b.2 < startRank n b.1 →
      s.pc = pc → RangeTree.RAM.At P pc (frag.code pc) → args s [slot b, quota] →
      addressFits w (slot b) addressBound →
      2*locations.length+8 < addressBound →
      (∀ f i, (f,i) ∈ locations → i < addressBound ∧ Nat.pair f i < addressBound) →
      sweepHeader s b → sweepState s b done locations →
      let stop := min (done+quota) locations.length
      FragmentRun P ω s (pc + frag.size) (slot b) (C * (1 + (stop - done))) fun z =>
        if stop = locations.length then free z b
        else sweepHeader z b ∧ sweepState z b stop locations

def Need_native_dyadic_resume_range_build : Prop :=
    ∃ (frag : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n quota virtualLimit addressBound : ℕ}
        (b : Block) (pts : List Point) (locations : List (ℕ × ℕ))
        (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 → building b n →
      RangeTree.RAM.buildProgram.length + 1 < 2^w →
      s.pc = pc → RangeTree.RAM.At P pc (frag.code pc) → args s [slot b, quota] →
      inputFits w (pointWords pts) →
      (pointWords pts).length < addressBound →
      addressFits w (slot b) addressBound →
      8 < addressBound →
      (∀ j < virtualLimit, j < addressBound ∧ Nat.pair 1 j < addressBound) →
      2 * (locations.length + quota) + 1 < addressBound →
      BuildFits (w := w) virtualLimit pts (quota * (phaseSlots n b 1 + 1)) →
      payloadLog s b locations →
      checkpoint s b (pointWords pts) (wholeBuild pts (quota * phaseSlots n b 1)) →
      FragmentRun P ω s (pc + frag.size) (slot b) (C * (quota + 1)) fun z =>
        checkpoint z b (pointWords pts) (wholeBuild pts (quota * phaseSlots (n+1) b 1)) ∧
        (∃ locations', payloadLog z b locations' ∧ locations'.take locations.length = locations ∧
          locations'.length ≤ locations.length + quota) ∧
        (∀ i ≥ 4, i ≠ 7 → z.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
        ∀ f i, 3 ≤ f → f ≤ 5 → z.mem (addr (slot b) f i) = s.mem (addr (slot b) f i)

def Need_static_one_sided_errata_oracle_index : Prop :=
    ∃ (P : DynApproxIdx.Main.StaticErrataOracleIndex.OracleProgram) (c A : ℝ) (e d : ℕ),
      DynApproxIdx.Main.StaticErrataOracleIndex.Realizes P c A e d

end
end DynApproxIdx.Main.PrivateServiceAssembly
open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM hiding Op
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

namespace DynApproxIdx.Main.PrivateServiceAssembly
open DynApproxIdx.Main.IndexEntry

open DynApproxIdx.Main.FixedScaleController (Initialized observe)
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc overhead Result)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Stable Invariant)
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.NativeGoodPathSupport (combined)
open DynApproxIdx.Main.NativeGoodHandlerCoreWindow (AfterGate slotPc Reentry Step)

open DynApproxIdx.Main.FlatIndex (isQuery wrap nextPc)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (editHistory)
open DynApproxIdx.Main.NativeRestrictedTrace (OperationResult)
open DynApproxIdx.Main.ReplayArray

def Segment {w : ℕ} (R : Program) (η : ℕ → BitVec w) (x : Config w) (s t : ℕ) (S : ℝ) : Prop :=
  (∀ j < t, ¬IsCompleted R (run R η x j)) ∧
  (∀ j ≤ t, LeReal (resident s (run R η x j).mem) S) ∧
  ∀ j, 128 ≤ j → j < high s 0 → (run R η x t).mem j = x.mem j

abbrev Rep (w : ℕ) := List Op → List ℕ → Table → ℕ → (ℕ → BitVec w) → Prop

def Fragments {w : ℕ} (f : ℕ → Program) (η : ℕ → BitVec w) (I : Rep w)
    (σ : List Op) (s k i : ℕ) (o : Op) (bad : Prop) (S B : ℝ) : Prop :=
  ∀ (R : Program) (pc : ℕ) (x : Config w) (D : Table), x.pc = pc → At R pc (f pc) →
    Args s k (textAt σ i).length o x →
    I (editHistory σ i) (textAt σ i) D x.coinPos (slice s x.mem) →
    ∃ (u v : ℕ) (E : Table), Segment R η x s u S ∧ Segment R η (run R η x u) s v S ∧
      let y := run R η (run R η x u) v
      y.input = [] ∧
      I (editHistory σ (i+1)) (textAt σ (i+1)) E y.coinPos (slice s y.mem) ∧
      ((∃ out, y.pc = startPc 0 0 ∧ y.output = x.output ++ out ∧
        Evidence D E (textAt σ i) (textAt σ (i+1)) o k out ((u : ℝ) + v) B bad) ∨
       (E = D ∧ textAt σ (i+1) = textAt σ i ∧
        ∃ κ P, o = .qry κ P ∧ bad ∧ y.output = x.output ∧ y.pc = pc+(f pc).length ∧
          PreparedPattern s k (textAt σ i).length κ P (observe y).mem))

def Assembly (c : ℝ) (e : ℕ) (a : ℝ) (ed qu : ℕ → Program) (A : ℝ) (d : ℕ) : Prop :=
  0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ → 4^k < s →
    ∀ w : ℕ, d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
    let L := Real.logb 2 s
    let F := c^k * L^k / (Nat.factorial k : ℝ)
    let space := A * s * F * L^e
    ∃ (fault : ℕ → Set (ℕ → BitVec w)) (I : (ℕ → BitVec w) → Rep w),
      (∀ i < σ.length, coinMeasure w (fault i) ≤ ENNReal.ofReal ((s : ℝ)^(-a))) ∧
      (∀ η, ∃ D : Table, D.live = ∅ ∧ I η [] [] D 0 (fun _ => 0)) ∧
      ∀ η i o, σ[i]? = some o →
        (∀ D coins m, I η (editHistory σ i) (textAt σ i) D coins m →
          LeReal {j | m j ≠ 0}.encard space) ∧
        ((∀ κ P, o = .qry κ P → directCount k (textAt σ i).length P.length κ = none) →
          Fragments (if isQuery o then qu else ed) η (I η) σ s k i o (η ∈ fault i) space
            (A * (F + queryCharge k σ i) * L^e))

def Construction : Prop :=
  Need_native_range_tree_build_fragment →
  Need_native_range_tree_erase_report_fragments →
  Need_native_range_tree_first_witness_fragment →
  Need_native_dyadic_apply_point_deletes →
  Need_native_dyadic_current_singleton →
  Need_native_dyadic_reclaim_slot_slice →
  Need_native_dyadic_resume_range_build →
  Need_static_one_sided_errata_oracle_index →
  AggregateBounds →
  ∃ c : ℝ, 192 ≤ c ∧ ∃ e : ℕ, ∀ a : ℝ, 0 < a →
    ∃ (ed qu : ℕ → Program) (A : ℝ) (d : ℕ), Assembly c e a ed qu A d

end DynApproxIdx.Main.PrivateServiceAssembly


