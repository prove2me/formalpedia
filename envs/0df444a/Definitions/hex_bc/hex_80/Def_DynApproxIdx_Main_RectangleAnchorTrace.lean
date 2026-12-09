-- Prove2me | Definitions.hex_bc.hex_80.Def_DynApproxIdx_Main_RectangleAnchorTrace
-- name    : DynApproxIdx_Main_RectangleAnchorTrace
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:34:28.1015+00:00
-- url     : https://prove2.me/theorems/bc80b669-3807-59c5-8cdc-76c6ba911ec3
-- title:
--   Two-sided rectangle traces from actual text anchors
-- statement:
--   The actual static two-dimensional edit or Hamming lookup on the two run-radius strings of every physical parse anchor. Each returned identifier is projected to its pattern slot, layer, and true raw endpoint. Short windows, their least near owner, and actual extended-block windows form the concrete query trace.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 7, 8 and 9, in particular the local two-sided anchor lookups, their O(k)-size windows and isolated-right marked-block reporting.

import Definitions.hex_85.hex_17.Def_DynApproxIdx_Main_NativeSweep
import Definitions.hex_ff.hex_f6.Def_DynApproxIdx_Main_LocalRunContext
import Definitions.hex_78.hex_1f.Def_DynApproxIdx_Main_NestingEditRectangles
import Definitions.hex_57.hex_35.Def_DynApproxIdx_Main_NestingSubstitutionRectangles
import Definitions.hex_7c.hex_12.Def_DynApproxIdx_Main_WindowSearch

namespace DynApproxIdx.Main.AnchorRect

open PMEdits.Main

def rawBoundary (s : List ParseSymbol) (i : ℕ) := (fragmentSpelling (s.take i)).length

noncomputable def slots (p : List ParseSymbol) (radius : ℕ) := (patternSplitNodes p radius).toList

noncomputable def ids (t : List ParseSymbol) (radius : ℕ) : List ℕ := by
  classical
  exact ((Finset.range t.length).filter (fun i => RunBoundaryAnchor t i radius)).toList

noncomputable def splitAtSlot (p : List ParseSymbol) (radius slot : ℕ) :=
  rawBoundary p ((slots p radius).getD slot 0+1)

/-- The actual two-sided dictionary query, including the reversal of its left pattern
and every left dictionary string. The identifier of a text anchor is its layer index. -/
noncomputable def queryAt (κ : QKind) (k : ℕ) (P : List ℕ) (p t : List ParseSymbol)
    (alpha reach slot : ℕ) : Set ℕ :=
  let anchors:=ids t alpha
  let cut:=splitAtSlot p alpha slot
  let left:=fun i => (runAnchorWords t i reach).1.reverse
  let right:=fun i => (runAnchorWords t i reach).2
  match κ with
  | .oneE | .allE => NestingEdits.query anchors Set.univ left right P.length k (P.take cut).reverse (P.drop cut)
  | .oneH | .allH => NestingSubstitutions.queryH anchors Set.univ left right P.length k (P.take cut).reverse (P.drop cut)

/-- Every returned identifier yields the tagged split slot, layer, and actual raw
text endpoint used by the fixed-scale trace. -/
noncomputable def records (κ : QKind) (k v : ℕ) (P : List ℕ) (p t : List ParseSymbol)
    (alpha reach : ℕ) : Finset SplitRecord := by
  classical
  exact (Finset.range (slots p alpha).length).biUnion fun slot =>
    (((ids t alpha).toFinset.filter (fun i => i∈queryAt κ k P p t alpha reach slot)).image
      (fun i => (slot,v,rawBoundary t (i+1))))

/-- A fixed split must satisfy the two distances with a single total error budget.
Hamming queries use equal-length fragments on each side. -/
def pairMatch (κ : QKind) (k : ℕ) (L X R Y : List ℕ) : Prop :=
  match κ with
  | .oneE | .allE => ed L X+ed R Y ≤ k
  | .oneH | .allH => X.length=L.length ∧ Y.length=R.length ∧
      HammingSumset729.Approximation.distance L X+HammingSumset729.Approximation.distance R Y ≤ k

def Witness (κ : QKind) (k : ℕ) (P T : List ℕ) (cut lo center hi a b : ℕ) :=
  lo ≤ a ∧ a ≤ center ∧ center ≤ b ∧ b ≤ hi ∧
    pairMatch κ k (P.take cut) (frag T a center) (P.drop cut) (frag T center b)

def searchLo (cut center k : ℕ) := center-(cut+k)
def searchHi (m cut center k : ℕ) := center+m+2*k-cut

noncomputable def shortHits (κ : QKind) (k : ℕ) (P T : List ℕ) (cut center : ℕ) :=
  windowStarts k P T κ (searchLo cut center k) (searchHi P.length cut center k)

/-- The owner's only role is charging. It is the least genuine short-window
start within k original letters of the reported aligned split. -/
noncomputable def recordOwner (κ : QKind) (k : ℕ) (P T : List ℕ) (cut center : ℕ) : ℕ := by
  classical
  exact if h : ∃ a∈shortHits κ k P T cut center, a+cut ≤ center+k ∧ center ≤ a+cut+k then Nat.find h else 0

noncomputable def trace (κ : QKind) (k v : ℕ) (P T : List ℕ) (p t : List ParseSymbol) (alpha reach : ℕ) : AnchorTrace where
  slots := (slots p alpha).length
  levels := v+1
  splitPos := splitAtSlot p alpha
  records := records κ k v P p t alpha reach
  owner := fun r => recordOwner κ k P T (splitAtSlot p alpha r.1) r.2.2
  hits := fun r => shortHits κ k P T (splitAtSlot p alpha r.1) r.2.2
  raw := extendedStarts k P T κ

/-- The measured BMRD step count and the actual output stream for a pattern. -/
def PatternRun (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (alpha : ℕ) {w : ℕ} (ω : ℕ → BitVec w)
    (steps : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ) : Prop :=
  let lam:=max 1 ops.length
  let cap:=5*k*lam
  let f:=patternLevelOracle P ops
  let out:=oRun balancedOracleProgram ω k P.length lam f steps
  Halted balancedOracleProgram out.1 ∧ out.2 ≤ steps ∧
  steps ≤ 30+(4*k+10)*(lam+1)*(120+12*Nat.clog 2 P.length)+10*cap+8*lam+12 ∧
  out.1.output=(qs.flatMap fun q => [1,q.1,q.2])++[0,I.length]++(I.flatMap fun q => [q.1,q.2])++[v] ∧
  IsBMRDOutput k P.length f I v ∧ I.length ≤ cap ∧ v ≤ ops.length ∧
  (parseRuns (layer v)).length ≤ I.length*(2*ops.length+1) ∧
  (patternSplitNodes (layer v) alpha).card ≤ (cap*(2*ops.length+1)+1)*(2*alpha+1)

/-- The short windows and the complete duplicate-free outputs of the actual
two-sided rectangle transcript, with all output-dependent work charged. -/
def Result (κ : QKind) (k : ℕ) (P T : List ℕ) (a : AnchorTrace) : Prop :=
  let A:=occurrenceStarts k P T κ
  let out:=recoveryOutput T.length P.length a.seeds a.raw
  let order:=recoveryOrder T.length P.length a.seeds a.raw
  AnchorGeometry k A a ∧ RecoveryGeometry T.length P.length A a.seeds a.raw ∧
    a.records.card ≤ A.card*a.slots*a.levels*(2*k+1) ∧ a.work T.length P.length ≤ a.fanout k*A.card ∧
    out.Nodup ∧ (∀ x, x∈out ↔ x∈queryPositions k P T κ) ∧
    order.length ≤ 2*A.card ∧ (∑ i∈order.toFinset,(a.raw i).card) ≤ 3*A.card ∧
    (a.seeds.Nonempty ↔ A.Nonempty) ∧
    (∀ out, TraceOutput T.length P.length κ a out → AnswerOK k P T out κ)

end DynApproxIdx.Main.AnchorRect


