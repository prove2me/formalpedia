-- Prove2me | Definitions.hex_f8.hex_7d.Def_DynApproxIdx_Main_NativeRunLetterEdit
-- name    : DynApproxIdx_Main_NativeRunLetterEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:39:17.205524+00:00
-- url     : https://prove2.me/theorems/f87dd9e4-a546-586a-bc3c-13a04f66bdf9
-- title:
--   Compose the physical letter ingress with the running edit directory
-- statement:
--   Given the physical readiness and schedule, one RAM fragment executes the letter ingress and all parse edits, maintains the input and output transcript, and tracks prefix space across the concatenated program.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory

namespace DynApproxIdx.Main.NativeRunLetterEdit
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair NativeRunEditDirectory
open NativeLetterIngress NativeStartEditDirectory OrderedNameTable SignatureArena

def startAt (pc : ℕ) := pc+NativeStartEditDirectory.program.emit.size
def code (pc : ℕ) := NativeStartEditDirectory.program.emit.code pc ++ NativeEditDirectoryWalk.code (startAt pc)
def exitAt (pc : ℕ) := NativeEditDirectoryWalk.exitAt (startAt pc)
def budget (t : Table) (base : Option Bin) (e : Edit) := (NativeStartEditDirectory.program.emit.size+2)*(duration t base e+5)
def initial (e : Edit) (T : List ℕ) (i : ℕ) := Cut e i (editLetter e T i)
def textChange (e : Edit) (T : List ℕ) (i : ℕ) := ((e.operation i).apply T).map ParseSymbol.letter

def Spec := ∀ (w pc : ℕ) (K : Context w) (finish : Acceptance w) (layers : List LocalParseSplice.Layer)
    (B top wb bo bn row rb p i : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit) (base : Option Bin) (T : List ℕ)
    (s : Config w) (time slack : ℕ),
  K.pc=startAt pc → 8*(NativeStartEditDirectory.program.degree+1)*Nat.clog 2 (K.σ+3) ≤ w →
  Input (cap K.σ) B top wb (middle e bo bn) row rb p i t L e base T (TemporarySideJournal.observe s) →
  (s.mem DualPatchFringes.oldMiddle).toNat=bo → (s.mem DualPatchFringes.newMiddle).toNat=bn →
  (∀ (u d : NatState) (c : Config w) (words : ℕ) (L' : List ParseSymbol),
    Prepared (cap K.σ) B top wb bo bn row rb i t L e T (TemporarySideJournal.observe s) u d words L' →
    Matches d (view c) → c.pc=startAt pc → c.coinPos=s.coinPos →
    Schedule K finish layers (initial e T i) 0 (T.map ParseSymbol.letter) (textChange e T i) c time slack) →
  At K.P pc (code pc) → s.pc=pc →
  let patch := (LocalParseSplice.update layers (initial e T i)).2
  let passes:=layers.map Prod.fst
  ∃ k,k ≤ budget t base e+time+NativeSelectEditPass.budget ∧ let d:=run K.P K.ω s k
    d.pc=exitAt pc ∧ (d.mem passCell).toNat=K.H ∧ finish patch d ∧
    LocalParseSplice.applies patch (IndexedFragmentKeys.topLayer (T.map ParseSymbol.letter) passes) (IndexedFragmentKeys.topLayer (textChange e T i) passes) ∧
    patch.old.length ≤ e.oldLength+2*layers.length ∧ patch.new.length ≤ e.newLength+2*layers.length ∧
    d.input=s.input ∧ d.output=s.output ∧ (∀i < k,¬IsCompleted K.P (run K.P K.ω s i)) ∧ ∀i ≤ k,
      usedCells (run K.P K.ω s i) ≤ usedCells s+↑k+↑slack
end DynApproxIdx.Main.NativeRunLetterEdit


