-- Prove2me | Definitions.hex_14.hex_d1.Def_DynApproxIdx_Main_NativeRefreshLinkedFringes
-- name    : DynApproxIdx_Main_NativeRefreshLinkedFringes
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:52:49.843757+00:00
-- url     : https://prove2.me/theorems/14d153af-24ee-5b2a-b916-9a1a7f9fdb86
-- title:
--   Linked width refresh preserving the measured substring output
-- statement:
--   The linked word RAM installs the complete width invariant for both emitted descriptor slabs. It keeps the exact substring output, canonical dictionary, earlier widths, and the coin cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of sampled substring output and width installation.

import Definitions.hex_dd.hex_07.Def_DynApproxIdx_Main_NativeRefreshFringeWidths
import Definitions.hex_ab.hex_26.Def_DynApproxIdx_Main_NativeRunSampledArmFrame

namespace DynApproxIdx.Main.NativeRefreshLinkedFringes
open DynBrooks RangeTree.RAM TemporarySideJournal NativeFringeLayerController
open NativeSubstringArmExecution SubstringFringeView OrderedNameTable NativeRefreshFringeWidths

def Spec := ∀ (σ w wb top words pc : ℕ) (a : Invocation) (v : View) (s : NatState) (L : List ParseSymbol) (t : Table)
    (left right : Slab) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Outputs a top words (cap σ) v s L t left right → NativePatchRelay.widthPlane wb s.mem a.vocab →
  128 ≤ wb → wb+L.length < cap σ → 128 ≤ a.header → a.header+11 < cap σ →
  top+words ≤ wb → wb+L.length ≤ a.header →
  fits (cap σ) wb L.length left → fits (cap σ) wb L.length right →
  s.mem 63=a.header → s.mem a.header=wb → (∀x∈v.left++v.right,x.spell.length < cap σ) →
  8*(program.degree+1)*Nat.clog 2 (σ+3) ≤ w → At P pc (program.emit.code pc) → c.pc=pc → Matches s (view c) →
  ∃ (k : ℕ) (d : NatState),k≤(program.emit.size+2)*(3*v.fringe+7) ∧ let f:=run P ω c k
    f.pc=pc+program.emit.size ∧ Matches d (view f) ∧
    Outputs a top words (cap σ) v d L t left right ∧ NativePatchRelay.widthPlane wb d.mem L ∧ f.input=c.input ∧ f.output=c.output ∧
    (∀i,Outside 64 i → i∉NativeRefreshFringeWidths.touched → (i < wb ∨ wb+L.length ≤ i) → f.mem i=c.mem i) ∧
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,(run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j) ≤ usedCells c+j
end DynApproxIdx.Main.NativeRefreshLinkedFringes


