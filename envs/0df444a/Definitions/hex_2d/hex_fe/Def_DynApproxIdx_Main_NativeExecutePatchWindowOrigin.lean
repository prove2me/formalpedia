-- Prove2me | Definitions.hex_2d.hex_fe.Def_DynApproxIdx_Main_NativeExecutePatchWindowOrigin
-- name    : DynApproxIdx_Main_NativeExecutePatchWindowOrigin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:45:17.194748+00:00
-- url     : https://prove2.me/theorems/2dfeb44e-6ca9-56bc-ab97-ce49ca830e97
-- title:
--   Patch window with dictionary provenance
-- statement:
--   Loading, emitting and publishing one serialized patch window has all the guarantees of the plain patch window, and in addition every record of the extended dictionary below the old heap cursor is a record of the input dictionary placed at the root stored in the header.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_a7.hex_8e.Def_DynApproxIdx_Main_NativeExecutePatchWindow
import Definitions.hex_89.hex_dd.Def_DynApproxIdx_Main_NativeSpliceProvenance

namespace DynApproxIdx.Main.NativeExecutePatchWindowOrigin
open DynBrooks RangeTree.RAM SignatureArena NativePatchWindowLoad NativeRunBoundaries NativeInternedParsePass
open NativeNumericFormation NativeNumericBatch NativePatchEmission NumericParsePass OrderedNameTable NativeExecutePatchWindow
open SignatureProvenance (optional)

/-- One serialized patch window, emitted and published, with the provenance of the extended
dictionary: its records below the old cursor are records of the input dictionary as placed at
the root read from the header. -/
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
    (∀ j∈optional g 50 out.2,j<top → j∈optional ((SignatureArena.observe c).put 50 root) 50 t) ∧
    wordsAt g.mem start (named w t rows) ∧
    (∀ i,Outside 64 i → i≠NativePatchWindowCommit.topField → i≠NativePatchWindowCommit.rootField → i≠startField which →
      i≠startField which+1 → (d.mem i).toNat=g.mem i) ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i,Outside 64 i → i∉NativePatchWindowLoad.changed → i∉registers →
      (i < top ∨ top+words ≤ i) → (i < start ∨ last ≤ i) → i≠NativePatchWindowCommit.topField → i≠NativePatchWindowCommit.rootField →
      i≠startField which → i≠startField which+1 → d.mem i=c.mem i) ∧
    (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,
      (run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i) ≤ usedCells c+↑cost
end DynApproxIdx.Main.NativeExecutePatchWindowOrigin


