-- Prove2me | Definitions.hex_93.hex_b7.Def_DynApproxIdx_Main_NativeFallbackImage
-- name    : DynApproxIdx_Main_NativeFallbackImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:31:23.923034+00:00
-- url     : https://prove2.me/theorems/93b729fe-be71-5840-807d-d2e51985c7d0
-- title:
--   The fallback image of the fixed-scale machine
-- statement:
--   The pattern and snapshot windows, closed-form cost and growth bounds of fallback operations, the fallback memory image after a given number of operations, and per-operation numeric facts.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive
import Definitions.hex_20.hex_a1.Def_DynApproxIdx_Main_NativeRejectedEditHandler
import Definitions.hex_9f.hex_2b.Def_DynApproxIdx_Main_NativeCellCountFrame
import Definitions.hex_f1.hex_5a.Def_DynApproxIdx_Main_NativeFixedScaleHandlers

namespace DynApproxIdx.Main.NativeFallbackImage
open DynBrooks RangeTree.RAM SignatureArena OrderedNameTable
open FixedScaleController (header)
open NativeFallbackEditFrame (base)
open NativeRejectedHardQuery (gateTime commitTime)
open NativeEnterRejectedMode (pattern snapshot scratch width)
open NativeRejectedLive (Live)
open NativeCellCountFrame (cellsIn)

/-- The pattern and snapshot prefixes of length `M` and the raw search workspace. -/
def windows (U inv M : ℕ) : Finset ℕ :=
  Finset.Ico (pattern U inv) (pattern U inv+M) ∪ Finset.Ico (snapshot U inv) (snapshot U inv+M) ∪
    NativeRawSearchSpace.workspace (scratch U inv)

/-- Heap cells outside the windows. -/
def outside (U inv M : ℕ) : Set ℕ := {j | 128 ≤ j ∧ j∉windows U inv M}

def depthBound (M : ℕ) := 2*Nat.log 2 (M+1)
def nameBound (U : ℕ) := Nat.log 2 (U+2)+1
def spliceBound (M : ℕ) := Nat.log 2 (M+2)+1

/-- A bound on one fallback edit's time and transient cells. -/
def editCost (U M : ℕ) :=
  gateTime+((NativeRunRejectedEdit.program.emit.size+2)*
    (1800*nameBound U^2+30+(4*depthBound M+30)+35+1700*spliceBound M^2)+1+commitTime)

/-- A bound on one fallback query's transient cells. -/
def queryCost (M : ℕ) :=
  gateTime+(((NativeFallbackQueryInput.program base).emit.size+2)*(4*M+13)+
    (NativeRawSnapshot.program.emit.size+2)*((4*depthBound M+8)*M+2)+136)+commitTime

/-- A bound on the heap cells one fallback edit adds outside the windows. -/
def growth (U M : ℕ) := 1120*nameBound U^2+13+1100*spliceBound M^2+18

/-- The memory image of the fallback mode after `count` operations: the live raw text of `T`
with a nonempty vocabulary and room for the remaining `N-count` edits, at most `X+count·E`
nonzero heap cells outside the windows, and per-operation costs within `C`. -/
def Fallback {w : ℕ} (sc M X E N C : ℕ) (T : List ℕ) (m : ℕ → BitVec w) : Prop :=
  let count:=(m (header+2)).toNat
  ∃ (U inv B top : ℕ) (t : Table) (L : List ParseSymbol) (old : Table),
    Live (cap sc) U inv B top t L old T ⟨fun j=>(m j).toNat,[],[]⟩ ∧
    count ≤ N ∧ 0 < L.length ∧ L.length+(N-count)+8 ≤ U ∧ B ≤ sc+1 ∧ M ≤ U ∧
    top+(N-count)*E ≤ width U ∧
    cellsIn m (outside U inv M) ≤ (X+count*E : ℕ) ∧
    growth U M ≤ E ∧ editCost U M ≤ C ∧ queryCost M ≤ C

/-- Numeric facts about the operation `i` of the sequence and the word size. -/
structure Fits (sc w M N k : ℕ) (σ : List Op) (i : ℕ) (o : Op) : Prop where
  index : σ[i]?=some o ∧ i < N ∧ N+1 < cap sc
  valid : o.Valid (textAt σ i)
  lengths : (textAt σ i).length < M ∧ (textAt σ (i+1)).length < M ∧ (textAt σ (i+1)).length+1 < cap sc
  letters : ∀a∈textAt σ (i+1),a ≤ sc
  query : ∀κ P,o=.qry κ P → P.length < M ∧ (∀j∈P,j < cap sc) ∧
    NativeApproximatePath.paths (ShortWindow.canEdit κ) k < cap sc
  threshold : k < cap sc ∧ 3 ≤ sc
  width : NativeCommitRejectedEdit.Width sc w ∧ 0 < w ∧
    8*((NativeFallbackGate.loadFlag NativeRejectedHardQuery.flagCell).degree+1)*Nat.clog 2 (sc+3)≤w ∧
    NativeRejectedHardQuery.Width sc w base
end DynApproxIdx.Main.NativeFallbackImage


