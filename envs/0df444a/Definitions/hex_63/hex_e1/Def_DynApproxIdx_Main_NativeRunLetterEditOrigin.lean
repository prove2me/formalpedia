-- Prove2me | Definitions.hex_63.hex_e1.Def_DynApproxIdx_Main_NativeRunLetterEditOrigin
-- name    : DynApproxIdx_Main_NativeRunLetterEditOrigin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T13:04:35.948884+00:00
-- url     : https://prove2.me/theorems/63e1e7d1-3598-548d-91d0-e83ac4d2be8e
-- title:
--   Whole-letter native edit with dictionary provenance
-- statement:
--   The native start routine prepares the edited letter and its measured middle words. If the remaining edit layers satisfy the provenance-carrying directory schedule, the combined RAM execution reaches the accepted final state, applies the edit to the indexed text, preserves the exact output and input, and obeys the composed time and space bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; composition of the native letter-ingress setup with the measured edit directory.

import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory
import Definitions.hex_5d.hex_17.Def_DynApproxIdx_Main_NativeRunEditDirectoryOrigin

namespace DynApproxIdx.Main.NativeRunLetterEditOrigin
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair NativeRunEditDirectory NativeRunEditDirectoryOrigin
open NativeLetterIngress NativeStartEditDirectory OrderedNameTable SignatureArena

def startAt (pc : ℕ) := pc+NativeStartEditDirectory.program.emit.size
def code (pc : ℕ) := NativeStartEditDirectory.program.emit.code pc ++ NativeEditDirectoryWalk.code (startAt pc)
def exitAt (pc : ℕ) := NativeEditDirectoryWalk.exitAt (startAt pc)
def budget (t : Table) (base : Option Bin) (e : Edit) := (NativeStartEditDirectory.program.emit.size+2)*(duration t base e+5)
def initial (e : Edit) (T : List ℕ) (i : ℕ) := Cut e i (editLetter e T i)
def textChange (e : Edit) (T : List ℕ) (i : ℕ) := ((e.operation i).apply T).map ParseSymbol.letter

def Spec := ∀ (w pc : ℕ) (K : NativeRunEditDirectory.Context w) (finish : Acceptance w) (layers : List LocalParseSplice.Layer)
    (B top wb bo bn row rb p i : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit) (base : Option Bin) (T : List ℕ)
    (s : Config w) (time slack : ℕ),
  K.pc=startAt pc → 8*(NativeStartEditDirectory.program.degree+1)*Nat.clog 2 (K.σ+3) ≤ w →
  Input (cap K.σ) B top wb (middle e bo bn) row rb p i t L e base T (TemporarySideJournal.observe s) →
  (s.mem DualPatchFringes.oldMiddle).toNat=bo → (s.mem DualPatchFringes.newMiddle).toNat=bn →
  (∀ (u d : NatState) (c : Config w) (words : ℕ) (L' : List ParseSymbol),
    Prepared (cap K.σ) B top wb bo bn row rb i t L e T (TemporarySideJournal.observe s) u d words L' →
    Matches d (view c) → c.pc=startAt pc → c.coinPos=s.coinPos →
    NativeRunEditDirectoryOrigin.Schedule K finish layers (initial e T i) 0 (T.map ParseSymbol.letter) (textChange e T i) c time slack) →
  At K.P pc (code pc) → s.pc=pc →
  let patch := (LocalParseSplice.update layers (initial e T i)).2
  let passes:=layers.map Prod.fst
  ∃ k,k ≤ budget t base e+time+NativeSelectEditPass.budget ∧ let d:=run K.P K.ω s k
    d.pc=exitAt pc ∧ (d.mem passCell).toNat=K.H ∧ finish patch d ∧
    LocalParseSplice.applies patch (IndexedFragmentKeys.topLayer (T.map ParseSymbol.letter) passes) (IndexedFragmentKeys.topLayer (textChange e T i) passes) ∧
    patch.old.length ≤ e.oldLength+2*layers.length ∧ patch.new.length ≤ e.newLength+2*layers.length ∧
    d.input=s.input ∧ d.output=s.output ∧ (∀i < k,¬IsCompleted K.P (run K.P K.ω s i)) ∧ ∀i ≤ k,
      usedCells (run K.P K.ω s i) ≤ usedCells s+↑k+↑slack
end DynApproxIdx.Main.NativeRunLetterEditOrigin


