-- Prove2me | Definitions.hex_d9.hex_cb.Def_DynApproxIdx_Main_NativeGoodEditIngress
-- name    : DynApproxIdx_Main_NativeGoodEditIngress
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T23:28:48.418065+00:00
-- url     : https://prove2.me/theorems/d9cb876c-7968-5b5d-ace4-1ce91dee1149
-- title:
--   Edit ingress from the good-mode live text image
-- statement:
--   A live fixed-scale text image with its mode flag clear can be switched into the raw-edit ingress frame while preserving all unrelated cells. The resulting frame supplies the exact inputs required by the already verified edit ingress routine.
-- source:
--   Supporting construction derived from the Prove2Me fixed-scale edit and rejected-mode live-image contracts.

import Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive
import Definitions.hex_e9.hex_4d.Def_DynApproxIdx_Main_NativeRunRejectedEdit

namespace DynApproxIdx.Main.NativeGoodEditIngress
open RangeTree.RAM NativeLetterIngress NativeRawBaseEdit NativeRejectedLive
open OrderedNameTable (Table)
open NativeRunRejectedEdit (spliceScale)
open NativeRawBaseEditMeaning (replacement)
open NativeEnterRejectedMode (width middle descriptor)
open SignatureArena (spliceWords)
open FixedScaleController (directory)
open NativeFallbackEditFrame (editRegisters)

/-- The edit-side raw image with the mode flag temporarily raised for the already-proved
rejected-mode ingress constructor. The indexed good mode keeps this flag clear between
operations; the edit handler can raise it while it installs the raw-edit input frame. -/
def GoodLive (R U inv B top : ℕ) (t : Table) (L : List ParseSymbol) (old : Table)
    (T : List ℕ) (s : NatState) : Prop :=
  s.mem NativeRejectedHardQuery.flagCell = 0 ∧
  NativeRejectedLive.Live R U inv B top t L old T (s.put NativeRejectedHardQuery.flagCell 1)

/-- Reuse the fallback live-text invariant to construct the exact ingress and register frame
needed before the raw edit routine. The result is deliberately phrased at the configured
state `u`, which is the state the handler must pass to `NativeLetterIngress.program`. -/
def Spec : Prop :=
  ∀ (R U inv B top i : ℕ) (t : Table) (L : List ParseSymbol) (old : Table)
    (T : List ℕ) (e : Edit) (s : NatState),
    GoodLive R U inv B top t L old T s →
    (e.operation i).Valid T → (e.radix B)^3 < R →
    top + allocated t e + NativeRawBaseReplacement.used e +
      1100 * (spliceScale T.length e.newLength)^2 ≤ width U →
    (∀ id < L.length + 1, top + allocated t e + NativeRawBaseReplacement.used e +
      spliceWords old (replacement e id) i e.oldLength ≤ width U) →
    let s' := s.put NativeRejectedHardQuery.flagCell 1
    s'.mem 4 = e.tag → s'.mem 45 = i → e.rawInput s' →
    ∃ u : NatState,
      u.mem 48 = inv ∧ u.mem 47 = width U ∧ u.mem 58 = middle U ∧
      u.mem 59 = descriptor U ∧
      (∀ j, j ∉ 63 :: editRegisters → u.mem j = s'.mem j) ∧
      NativeRawBaseEdit.Setup R B top (width U) (middle U) (descriptor U) inv
        (s'.mem directory) i t L e old T u
end DynApproxIdx.Main.NativeGoodEditIngress


