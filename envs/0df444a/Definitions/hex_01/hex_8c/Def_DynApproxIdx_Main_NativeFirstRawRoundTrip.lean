-- Prove2me | Definitions.hex_01.hex_8c.Def_DynApproxIdx_Main_NativeFirstRawRoundTrip
-- name    : DynApproxIdx_Main_NativeFirstRawRoundTrip
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:53:00.142403+00:00
-- url     : https://prove2.me/theorems/018c1a20-289a-50f9-8818-f1d08abb9ff2
-- title:
--   Physical first insertion with preservation of the indexed header
-- statement:
--   From the initialized state on the first insertion, exchange headers, run the bounded raw edit and exchange them back. The program restores all indexed heap cells below the raw allocation boundary except the fifteen saved fields. The next exchange exposes a valid singleton fallback ledger with a positive dictionary root. Time and occupied cells are bounded along the complete physical trace.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_32.hex_c7.Def_DynApproxIdx_Main_NativeFirstRawEditLink
import Definitions.hex_3f.hex_62.Def_DynApproxIdx_Main_NativeFirstRawLedger
import Definitions.hex_d5.hex_d2.Def_DynApproxIdx_Main_NativeInitialWindow
import Definitions.hex_0a.hex_2c.Def_DynApproxIdx_Main_NativeRawHeaderSwap

namespace DynApproxIdx.Main.NativeFirstRawRoundTrip
open DynBrooks RangeTree.RAM
open FixedScaleController (header directory firstSource levels)
open NativeFallbackWindowCapacity (Room perEdit peak initialTop)
open NativeRawHeaderSwap (Swapped base fields)
open NativeFallbackLedger (FallbackAt)
open NativeInitialWindow (Ready)

def rawAt (pc : ℕ) := pc+65
def restoreAt (pc : ℕ) := rawAt pc + NativeFirstRawEditLink.command.emit.size
def endAt (pc : ℕ) := restoreAt pc+65
def code (pc : ℕ) : Program :=
  NativeRawHeaderSwap.program.code pc ++
  (NativeFirstRawEditLink.code (rawAt pc) ++ NativeRawHeaderSwap.program.code (restoreAt pc))

/-- The active parse is still empty. Its immutable rows and header are
back in place. The raw singleton and private raw fields are saved for
the next exchange. This is before the first parse update and commit. -/
def Spec : Prop :=
  ∀ (w b k s sc a M N X pc : ℕ) (R : Program) (η : ℕ→BitVec w) (c : Config w),
    let H:=levels b s
    Room s sc M N → 1 ≤ N → a ≤ sc → s < cap sc → NativeFirstRawEditLink.Width sc w →
    0 < H → firstSource b s < 2^w → firstSource b s ≤ initialTop s →
    firstSource b s+15 ≤ X → Ready b s k a c →
    (c.mem (header+4)).toNat=directory → (c.mem (header+5)).toNat=H →
    c.pc=pc → At R pc (code pc) →
    ∃ t, let d:=run R η c t
      t ≤ 130+NativeFirstRawEditLink.work ∧ d.pc=endAt pc ∧
      d.input=[] ∧ d.output=c.output ∧
      (∀ j,128≤j → j < initialTop s → (j < base H ∨ base H+15≤j) → d.mem j=c.mem j) ∧
      (∀ m,Swapped H d.mem m →
        FallbackAt sc M X (perEdit s M) N (peak s M) 1 [a] m ∧
        0 < (m (header+9)).toNat) ∧
      (∀ j<t,¬ IsCompleted R (run R η c j)) ∧
      ∀ j≤t,(run R η c j).coinPos=0 ∧ usedCells (run R η c j)≤usedCells c+j

end DynApproxIdx.Main.NativeFirstRawRoundTrip


