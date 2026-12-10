-- Prove2me | Definitions.hex_81.hex_32.Def_DynApproxIdx_Main_NativeRefreshJournaledFringes
-- name    : DynApproxIdx_Main_NativeRefreshJournaledFringes
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:53:51.11598+00:00
-- url     : https://prove2.me/theorems/81320bff-9f24-5fa8-8f05-0cb8d06a9721
-- title:
--   Linked width refresh preserving the temporary cache journal cursor
-- statement:
--   The width pass uses the same register as the journal cursor. The linked wrapper preserves that cursor across width installation while keeping both compressed descriptor slabs and their updated canonical vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sampled layer output and transient query memory.

import Definitions.hex_dd.hex_07.Def_DynApproxIdx_Main_NativeRefreshFringeWidths
import Definitions.hex_14.hex_d1.Def_DynApproxIdx_Main_NativeRefreshLinkedFringes

namespace DynApproxIdx.Main.NativeRefreshJournaledFringes
open DynBrooks RangeTree.RAM TemporarySideJournal NativeFringeLayerController
open NativeSubstringArmExecution SubstringFringeView OrderedNameTable NativeRefreshFringeWidths

def program := Cmd.seq NativeExecuteJournaledArm.save (.seq NativeRefreshFringeWidths.program NativeExecuteJournaledArm.reload)
def changed : Finset ℕ := insert 18 NativeRefreshFringeWidths.touched

def Spec := ∀ (σ w wb top words pc journal : ℕ) (a : Invocation) (v : View) (s : NatState) (L : List ParseSymbol) (t : Table)
    (left right : Slab) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Outputs a top words (cap σ) v s L t left right → NativePatchRelay.widthPlane wb s.mem a.vocab →
  128 ≤ wb → wb+L.length < cap σ → 128 ≤ a.header → a.header+11 < cap σ →
  top+words ≤ wb → wb+L.length ≤ a.header →
  fits (cap σ) wb L.length left → fits (cap σ) wb L.length right →
  s.mem 60=journal → journal < cap σ → s.mem 63=a.header → s.mem a.header=wb → (∀x∈v.left++v.right,x.spell.length < cap σ) →
  8*(program.degree+1)*Nat.clog 2 (σ+3) ≤ w → At P pc (program.emit.code pc) → c.pc=pc → Matches s (view c) →
  ∃ (k : ℕ) (d : NatState),k≤(program.emit.size+2)*(3*v.fringe+9) ∧ let f:=run P ω c k
    f.pc=pc+program.emit.size ∧ Matches d (view f) ∧
    Outputs a top words (cap σ) v d L t left right ∧ NativePatchRelay.widthPlane wb d.mem L ∧ f.input=c.input ∧ f.output=c.output ∧ (f.mem 60).toNat=journal ∧
    (∀i,Outside 64 i → i∉changed → (i < wb ∨ wb+L.length ≤ i) → f.mem i=c.mem i) ∧
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,(run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j) ≤ usedCells c+j
end DynApproxIdx.Main.NativeRefreshJournaledFringes


