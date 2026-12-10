-- Prove2me | Definitions.hex_a7.hex_8e.Def_DynApproxIdx_Main_NativeExecutePatchWindow
-- name    : DynApproxIdx_Main_NativeExecutePatchWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:21:10.48966+00:00
-- url     : https://prove2.me/theorems/a78eb08a-e4c1-5241-864d-5cee17599abd
-- title:
--   Complete physical emission for a stored edit window
-- statement:
--   The native program loads a stored old or new span, compresses it with the retained boundary descriptors and publishes its output. The emitted descriptors identify the exact symbolic patch and use at most one row per narrow input token, even with arbitrarily long boundary runs.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_5e.hex_cf.Def_DynApproxIdx_Main_NativePatchWindowCommit

namespace DynApproxIdx.Main.NativeExecutePatchWindow
open DynBrooks RangeTree.RAM SignatureArena FixedScaleController NativePatchWindowLoad NativeRunBoundaries NativeInternedParsePass
open NativeNumericFormation NativeNumericBatch NativePatchEmission NumericParsePass OrderedNameTable

def loadCmd (x : Window) := NativePatchWindowLoad.load x
def putCmd (x : Window) := NativePatchWindowCommit.program x
def emissionAt (pc : ℕ) (x : Window) := pc+(loadCmd x).emit.size
def commitAt (pc : ℕ) (x : Window) (mode : Pass) := emissionAt pc x+(NativePatchEmission.program mode).emit.size
def endAt (pc : ℕ) (x : Window) (mode : Pass) := commitAt pc x mode+(putCmd x).emit.size

def code (pc : ℕ) (x : Window) (mode : Pass) : Program := (loadCmd x).emit.code pc ++
  ((NativePatchEmission.program mode).emit.code (emissionAt pc x) ++ (putCmd x).emit.code (commitAt pc x mode))

def budget (x : Window) (mode : Pass) (N n : ℕ) :=
  ((loadCmd x).emit.size+2)*7+((NativePatchEmission.program mode).emit.size+2)*(work N n+7)+((putCmd x).emit.size+2)*4

def Spec := ∀ (σ bits B top last U src root pc : ℕ) (which : Window) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (a b : Edge) (xs : List ℕ)
    (t : Table) (L ss : List ParseSymbol) (left right : Option FragmentRow) (S : Finset ParseSymbol) (P : Program) (ω : ℕ→BitVec bits) (c : Config bits),
  let n:=(narrow a b xs).length
  let N:=count t+n
  let rows:=items mode side (logical mode a b xs)
  let out:=pack t rows
  let target:=LocalParseSplice.emit (op mode S) left right ss
  NativePatchWindowLoad.Input (cap σ) B top last U src root which w side mode a b xs t (SignatureArena.observe c) →
  models t L → spells L xs ss → edgeMatches L a left → edgeMatches L b right →
  (∀i x,L[i]?=some x → w i=x.spell.length) → (mode=Pass.pairs → ∀i x,L[i]?=some x → (side i=true ↔ x∈S)) →
  8*((loadCmd which).degree+1)*Nat.clog 2 (σ+3) ≤ bits →
  8*((NativePatchEmission.program mode).degree+1)*Nat.clog 2 (σ+3) ≤ bits →
  8*((putCmd which).degree+1)*Nat.clog 2 (σ+3) ≤ bits → c.pc=pc → At P pc (code pc which mode) →
  ∃ (cost words start newRoot : ℕ) (L' : List ParseSymbol) (g : NatState),
    cost ≤ budget which mode N n ∧ words ≤ wordCharge N*n ∧ L <+: L' ∧ models out.2 L' ∧ spells L' out.1 target ∧
    L'.length ≤ L.length+n ∧ spans w rows target ∧ rows.length ≤ n ∧ src+3*n ≤ start ∧ start+6*rows.length=last ∧
    let d:=run P ω c cost
    d.pc=endAt pc which mode ∧ (d.mem NativePatchWindowCommit.topField).toNat=top+words ∧
    (d.mem NativePatchWindowCommit.rootField).toNat=newRoot ∧ (d.mem (startField which)).toNat=start ∧ (d.mem (startField which+1)).toNat=rows.length ∧
    g.mem 50=newRoot ∧ optionPlaced B (cap σ) (top+words) g 50 out.2 ∧
    wordsAt g.mem start (named w t rows) ∧
    (∀ i,Outside 64 i → i≠NativePatchWindowCommit.topField → i≠NativePatchWindowCommit.rootField → i≠startField which →
      i≠startField which+1 → (d.mem i).toNat=g.mem i) ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i,Outside 64 i → i∉NativePatchWindowLoad.changed → i∉registers →
      (i < top ∨ top+words ≤ i) → (i < start ∨ last ≤ i) → i≠NativePatchWindowCommit.topField → i≠NativePatchWindowCommit.rootField →
      i≠startField which → i≠startField which+1 → d.mem i=c.mem i) ∧
    (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,
      (run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i) ≤ usedCells c+↑cost
end DynApproxIdx.Main.NativeExecutePatchWindow


