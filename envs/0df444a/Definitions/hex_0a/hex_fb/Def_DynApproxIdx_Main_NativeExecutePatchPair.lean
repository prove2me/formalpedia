-- Prove2me | Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair
-- name    : DynApproxIdx_Main_NativeExecutePatchPair
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:22:14.072645+00:00
-- url     : https://prove2.me/theorems/0afba5df-0417-5642-aa30-e937d8ee15a0
-- title:
--   Physical paired emission of an edit boundary
-- statement:
--   The linked word RAM compresses both compact windows in order, threads the current vocabulary and allocation cursor, and preserves both the published count and the first slab while emitting the second.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_a7.hex_8e.Def_DynApproxIdx_Main_NativeExecutePatchWindow

namespace DynApproxIdx.Main.NativeExecutePatchPair
open DynBrooks RangeTree.RAM SignatureArena NativePatchWindowLoad NativeRunBoundaries NativeInternedParsePass
open NativeNumericFormation NativeNumericBatch NativePatchEmission NumericParsePass OrderedNameTable

structure Edges where
  lower : Edge
  upper : Edge
  left : Option FragmentRow
  right : Option FragmentRow
  side : Finset ParseSymbol
  mode : Pass
structure WindowData where
  ids : List ℕ
  text : List ParseSymbol
  middle : ℕ
  source : ℕ
  limit : ℕ

def WindowData.size (x : WindowData) (e : Edges) := (narrow e.lower e.upper x.ids).length
def WindowData.rows (x : WindowData) (e : Edges) (side : ℕ→Bool) := items e.mode side (logical e.mode e.lower e.upper x.ids)
def WindowData.target (x : WindowData) (e : Edges) := LocalParseSplice.emit (op e.mode e.side) e.left e.right x.text

def newAt (pc : ℕ) (mode : Pass) := NativeExecutePatchWindow.endAt pc .old mode
def endAt (pc : ℕ) (mode : Pass) := NativeExecutePatchWindow.endAt (newAt pc mode) .new mode

def code (pc : ℕ) (mode : Pass) : Program := NativeExecutePatchWindow.code pc .old mode ++ NativeExecutePatchWindow.code (newAt pc mode) .new mode

def Ready {bits : ℕ} (σ B top root : ℕ) (which : Window) (e : Edges) (x : WindowData) (w : ℕ→ℕ) (side : ℕ→Bool) (t : Table)
    (L : List ParseSymbol) (c : Config bits) :=
  157 < x.source ∧ 157 < top ∧
  NativePatchWindowLoad.Input (cap σ) B top x.limit x.middle x.source root which w side e.mode e.lower e.upper x.ids t (SignatureArena.observe c) ∧
  models t L ∧ spells L x.ids x.text ∧ edgeMatches L e.lower e.left ∧ edgeMatches L e.upper e.right ∧
  (∀i a,L[i]?=some a → w i=a.spell.length) ∧ (e.mode=Pass.pairs → ∀i a,L[i]?=some a → (side i=true ↔ a∈e.side))

def WordWidth (σ bits : ℕ) (e : Edges) :=
  (∀x,8*((NativeExecutePatchWindow.loadCmd x).degree+1)*Nat.clog 2 (σ+3) ≤ bits) ∧
  8*((NativePatchEmission.program e.mode).degree+1)*Nat.clog 2 (σ+3) ≤ bits ∧
  (∀x,8*((NativeExecutePatchWindow.putCmd x).degree+1)*Nat.clog 2 (σ+3) ≤ bits)

def Published {bits : ℕ} (σ B top words start root : ℕ) (e : Edges) (x : WindowData) (which : Window) (w : ℕ→ℕ) (side : ℕ→Bool)
    (t : Table) (L L' : List ParseSymbol) (g : NatState) (c : Config bits) :=
  let rs:=x.rows e side
  let out:=pack t rs
  words ≤ wordCharge (count t+x.size e)*(x.size e) ∧ L <+: L' ∧ models out.2 L' ∧ spells L' out.1 (x.target e) ∧
  L'.length ≤ L.length+x.size e ∧ spans w rs (x.target e) ∧ rs.length ≤ x.size e ∧ x.source+3*(x.size e) ≤ start ∧
  start+6*rs.length=x.limit ∧ g.mem 50=root ∧ optionPlaced B (cap σ) (top+words) g 50 out.2 ∧
  (c.mem NativePatchWindowCommit.topField).toNat=top+words ∧ (c.mem NativePatchWindowCommit.rootField).toNat=root ∧
  (c.mem (startField which)).toNat=start ∧ (c.mem (startField which+1)).toNat=rs.length ∧
  wordsAt (SignatureArena.observe c).mem start (named w t rs) ∧
  (∀i,Outside 64 i → i≠NativePatchWindowCommit.topField → i≠NativePatchWindowCommit.rootField → i≠startField which → i≠startField which+1 →
    (c.mem i).toNat=g.mem i)

def WindowFrame {bits : ℕ} (which : Window) (top words start last : ℕ) (s d : Config bits) :=
  ∀i,Outside 64 i → i∉NativePatchWindowLoad.changed → i∉registers →
    (i < top ∨ top+words ≤ i) → (i < start ∨ last ≤ i) →
    i≠NativePatchWindowCommit.topField → i≠NativePatchWindowCommit.rootField → i≠startField which → i≠startField which+1 → d.mem i=s.mem i

def ReadyAfterOld {bits : ℕ} (σ B top : ℕ) (e : Edges) (x y : WindowData) (w : ℕ→ℕ) (side : ℕ→Bool)
    (t : Table) (L : List ParseSymbol) (before : Config bits) :=
  ∀ (words start root : ℕ) (L' : List ParseSymbol) (g : NatState) (d : Config bits),
    Published σ B top words start root e x .old w side t L L' g d → WindowFrame .old top words start x.limit before d →
    let t':=(pack t (x.rows e side)).2
    Ready σ B (top+words) root .new e y w side t' L' d ∧
    top+words+wordCharge (count t'+y.size e)*(y.size e) ≤ start ∧
    (x.limit ≤ y.source ∨ y.limit ≤ start)

def Spec := ∀ (σ bits B top root pc : ℕ) (e : Edges) (x y : WindowData) (w : ℕ→ℕ) (side : ℕ→Bool)
    (t : Table) (L : List ParseSymbol) (P : Program) (ω : ℕ→BitVec bits) (c : Config bits),
  Ready σ B top root .old e x w side t L c → ReadyAfterOld σ B top e x y w side t L c →
  WordWidth σ bits e → At P pc (code pc e.mode) → c.pc=pc →
  ∃ (cost wo wn startOld startNew rootOld rootNew : ℕ) (L' L'' : List ParseSymbol) (gOld gNew : NatState) (u : Config bits),
    let t':=(pack t (x.rows e side)).2
    cost ≤ NativeExecutePatchWindow.budget .old e.mode (count t+x.size e) (x.size e)+
      NativeExecutePatchWindow.budget .new e.mode (count t'+y.size e) (y.size e) ∧
    let d:=run P ω c cost
    d.pc=endAt pc e.mode ∧
    Published σ B top wo startOld rootOld e x .old w side t L L' gOld u ∧
    Published σ B (top+wo) wn startNew rootNew e y .new w side t' L' L'' gNew d ∧
    (d.mem (startField .old)).toNat=startOld ∧ (d.mem (startField .old+1)).toNat=(x.rows e side).length ∧
    wordsAt (SignatureArena.observe d).mem startOld (named w t (x.rows e side)) ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → (i < top ∨ top+wo+wn ≤ i) → (i < startOld ∨ x.limit ≤ i) → (i < startNew ∨ y.limit ≤ i) →
      i≠NativePatchWindowCommit.topField → i≠NativePatchWindowCommit.rootField → i≠startField .old → i≠startField .old+1 →
      i≠startField .new → i≠startField .new+1 → d.mem i=c.mem i) ∧
    (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,(run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i) ≤ usedCells c+↑cost
end DynApproxIdx.Main.NativeExecutePatchPair


