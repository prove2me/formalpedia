-- Prove2me | Definitions.hex_aa.hex_60.Def_DynApproxIdx_Main_NativeGoodEditStartPrepared
-- name    : DynApproxIdx_Main_NativeGoodEditStartPrepared
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T01:33:03.144122+00:00
-- url     : https://prove2.me/theorems/aa60f4ba-a78f-53ed-835d-d5d477534012
-- title:
--   Prepared measured letter edit from the good-live raw text image
-- statement:
--   From the good-live raw text image, valid edit and capacity bounds, and the selected middle-buffer pointers, the actual five-command ingress prefix followed by the measured letter preparation constructs NativeStartEditDirectory.Prepared with its operation duration and allocation bounds. This is the prepared state consumed by the per-level repair schedule.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, dynamic dictionary and local parse repair construction.

import Definitions.hex_e2.hex_e1.Def_DynApproxIdx_Main_NativeGoodEditLetterStart
import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory

namespace DynApproxIdx.Main.NativeGoodEditStartPrepared
open RangeTree.RAM NativeLetterIngress NativeGoodEditLetterStart NativeGoodEditIngressProgram
open NativeGoodEditIngress NativeRawBaseEdit NativeStartEditDirectory
open NativeRejectedHardQuery NativeEnterRejectedMode DualPatchFringes

/-- Run the real ingress prefix and measured letter preparation from a good-live text image.
The result is the prepared state expected by the origin-aware per-level repair schedule. -/
def Spec : Prop :=
  ∀ (R U inv B top i : ℕ) (t : OrderedNameTable.Table) (L : List ParseSymbol)
    (old : OrderedNameTable.Table) (T : List ℕ) (e : Edit) (s : NatState),
    GoodLive R U inv B top t L old T s →
    (e.operation i).Valid T → (e.radix B)^3 < R →
    top + NativeLetterIngress.allocated t e + NativeRawBaseReplacement.used e +
      1100 * NativeRunRejectedEdit.spliceScale T.length e.newLength ^ 2 ≤ width U →
    (∀ id < L.length + 1, top + NativeLetterIngress.allocated t e +
      NativeRawBaseReplacement.used e +
      SignatureArena.spliceWords old (NativeRawBaseEditMeaning.replacement e id) i e.oldLength ≤ width U) →
    let s' := s.put flagCell 1
    s'.mem 4 = e.tag → s'.mem 45 = i → e.rawInput s' →
    s.mem oldMiddle = middle U → s.mem newMiddle = middle U →
    ∃ (cost words : ℕ) (s₀ u d : NatState) (L' : List ParseSymbol),
      cost ≤ NativeLetterIngress.duration t (old.map SignatureArena.encode) e + 5 ∧
      words ≤ NativeLetterIngress.allocated t e ∧
      BEval R (Cmd.seq (NativeGoodEditIngressProgram.program U inv)
        NativeStartEditDirectory.program) s (5+cost) d ∧
      NativeStartEditDirectory.Prepared R B top (width U) (middle U) (middle U)
        (descriptor U) inv i t L e T s₀ u d words L'

end DynApproxIdx.Main.NativeGoodEditStartPrepared


