-- Prove2me | Definitions.hex_cb.hex_e2.Def_DynApproxIdx_Main_ActualBodies21
-- name    : DynApproxIdx_Main_ActualBodies21
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-16T14:54:23.792573+00:00
-- url     : https://prove2.me/theorems/cbe2718e-5001-5a8d-951b-e8bf6d77fd42
-- title:
--   The repaired (E21) actual-body certificate: the pinned E19 split certificate without the empty-history Live conjunct
-- statement:
--   The repaired E21 actual-body certificate at the pinned image. `FirstActualBodiesAt21` is the first-edit branch (empty edit history) with the false `Live` conjunct of the E19 certificate removed: only the prefix limit, the repaired directory reserve (`DirectoryReserve19`) and the three native bodies (first-seed prefix, raw edit, directory walk) remain. `NonemptyActualBodiesAt21` is the E19 non-empty branch at the pinned image. `ActualBodiesAt21` is their conjunction.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3.2 and 8-9, Appendix B; the E21 certificate is the repaired E19/P20 certificate (the empty-history Live conjunct of the E19 certificate is false at the one-operation probe, see the machine-checked audit).

import Mathlib
import Definitions.hex_57.hex_9d.Def_DynApproxIdx_Main_ActualBodies19
import Definitions.hex_de.hex_de.Def_DynApproxIdx_Main_D02Assembly20At

set_option autoImplicit false

/-!
# The E21 actual-body certificate: the E19 split certificate at the pinned image,
# with the empty-history `Live` conjunct removed

Wave 27 (`results/FINDING-27.md`, `.ultramath/smxq5w1qf/m1/`) machine-checked that the
published E19 first branch `Wave24Edit.FirstActualBodiesAt19` (and its E20 pinned analogue
`Wave27Pin.FirstActualBodiesAt20`) is **false** at the one-operation probe
`k = 1, s = 2, σ = [Op.ins 0 0]`: its pre-edit conjunct

```
NativeRejectedLive.Live (cap (scaleBound k s σ)) (arenaSize 0 1 s) inv B top t names old
  (textAt σ i) (NativeGoodPairedImage.state (Function.update v.mem flagCell 1))
```

forces cell `141` of the pre-edit memory to be `inv + arenaSize 0 1 s > 0`
(`NativeRejectedLive.Live.config` at `base = 141`, `pattern U inv = inv + U`), while at
an empty edit history the image contains initialized states with `(v.mem 141).toNat = 0`
and `flagCell = 140 ≠ 141`.

The wave-19 chain's own `FirstActualBodiesAt19`
(`.scratch/chain/ActualBodies19.lean`, lines 158-183) carried **no** `Live` conjunct; it
produced the `Live` witness it needed for the allowance arithmetic at a *fresh* `NatState`
(`exists_emptyLive_at_pinnedFinalUniformImage17`, from the platform theorem
`native_good_empty_live_seed`).

This file is the E21 definition layer: the E19 split certificate moved to the published
pinned image `Wave25Pin.pinnedFinalUniformImage20`, with the `Live` conjunct deleted from
the **first** branch (the wave-19 shape: existentials `pre directory slack id rawImage`
only, and `bracketedEditLimit (none : Table) (none : Table) …`, matching the fresh empty
`Live` witness `Live … (none : Table) [] none [] st` produced by
`exists_emptyLive_at_pinned20`).  The nonempty branch keeps its `Live` conjunct: there
the pinned image's `HistoryGoodLedger` component is stated at
`NativeGoodPairedImage.state (Function.update m flagCell 1)` and its `Live.cursor`
writes cell `header + 7 = 135 = U`, which the pin fixes to `arenaSize 0 1 s`; that branch
is consistent with the pin (audited in `Audit21.lean`).

Definitions only: no inhabitant is claimed here, and no execution or resource bound is
asserted.
-/

namespace DynApproxIdx.Main

open DynBrooks
open RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header arenaSize levels)
open FixedScaleDispatch (machine startPc endPc charge overhead)
open FixedScaleInterface
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeAssembleCoinFixedScale (Handoff)
open NativeSimpleEdit (EditBody EditPrefix EditBodySlack)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open Wave9RouteA (editOfOp)
open Wave12Counting
open Wave12Edit
open Wave14Counting
open Wave16Edit
open Wave17Edit
open Wave17Counting
open Wave24Edit
open Wave25Pin

namespace Wave28Repair

/-- The **first-edit** certificate at the pinned E20 image, in the wave-19 shape: the E19
first branch with the `Live` conjunct **removed** (and `t old` fixed to `none` as in
wave 19, so that the fresh empty `Live` witness of `exists_emptyLive_at_pinned20`
matches `bracketedEditLimit (none : Table) (none : Table) …`).

All other fields are `Wave24Edit.FirstActualBodiesAt19`: the prefix limit, the repaired
`DirectoryReserve19`, and the three native bodies at the pinned image. -/
def FirstActualBodiesAt21 (queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  let entry := startPc 0 1
  let upd := endPc entry
  let updates := committedUpdates entry combinedUpdateBody
  let hard := upd + (updates upd).length
  let commit := upd + (combinedUpdateBody upd).length
  let R := machine 0 1 updates queries
  let space := spaceBudget (countingK18 C₀) 4 k s
  ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
    σ[i]? = some o →
    Invariant (pinnedFinalUniformImage20 w k s σ ops η) σ k entry i v →
    (∀ κ pat, o ≠ .qry κ pat) → editHistory σ i = [] → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ (pre directory slack id : ℕ) (rawImage : Image w),
        pre ≤ conditionalPrefixLimit ∧
        DirectoryReserve19 (countingK18 C₀) directory slack k s σ ∧
        ∃ preBody : EditPrefix R η u (rawPC upd) k (textAt σ i).length i pre,
          ∃ rawBody : EditBody R η rawImage σ k (directoryPC upd) i
            (run R η u preBody.cost)
            (bracketedEditLimit (none : Table) (none : Table) (editOfOp o)
              (FixedScaleInterface.updatePosition o) id),
            ∃ _directoryBody : EditBodySlack R η
              (pinnedFinalUniformImage20 w k s σ ops η) σ k commit i
              (run R η (run R η u preBody.cost) rawBody.cost) directory slack,
              True

/-- The **nonempty-history** certificate: `Wave24Edit.NonemptyActualBodiesAt19` at the
pinned image `pinnedFinalUniformImage20`.  Its `Live` conjunct is the ledger's own
(`HistoryGoodLedger … (Function.update m flagCell 1)`), whose cursor cell
`header + 7 = 135` is fixed to `arenaSize 0 1 s` by the pin, so the pinned image is
consistent with it. -/
def NonemptyActualBodiesAt21 (queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  let entry := startPc 0 1
  let upd := endPc entry
  let updates := committedUpdates entry combinedUpdateBody
  let hard := upd + (updates upd).length
  let commit := upd + (combinedUpdateBody upd).length
  let R := machine 0 1 updates queries
  let space := spaceBudget (countingK18 C₀) 4 k s
  ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
    σ[i]? = some o →
    Invariant (pinnedFinalUniformImage20 w k s σ ops η) σ k entry i v →
    (∀ κ pat, o ≠ .qry κ pat) → editHistory σ i ≠ [] → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ (n inv B top : ℕ) (t old : Table) (names : List ParseSymbol)
        (pre directory slack id : ℕ) (rawImage : Image w),
        NativeRejectedLive.Live (cap (scaleBound k s σ)) (arenaSize 0 1 s)
          inv B top t names old (textAt σ i)
          (NativeGoodPairedImage.state (Function.update v.mem flagCell 1)) ∧
        cellsIn (Function.update v.mem flagCell 1)
          (counted (arenaSize 0 1 s) inv (windowBound k σ)) ≤
            ((n * growthBudget17 0 1 k s σ : ℕ) : ℕ∞) ∧
        n < σ.length ∧ pre ≤ conditionalPrefixLimit ∧
        DirectoryReserve19 (countingK18 C₀) directory slack k s σ ∧
        ∃ preBody : EditPrefix R η u (rawPC upd) k (textAt σ i).length i pre,
          ∃ rawBody : EditBody R η rawImage σ k (directoryPC upd) i
            (run R η u preBody.cost)
            (bracketedEditLimit t old (editOfOp o)
              (FixedScaleInterface.updatePosition o) id),
            ∃ _directoryBody : EditBodySlack R η
              (pinnedFinalUniformImage20 w k s σ ops η) σ k commit i
              (run R η (run R η u preBody.cost) rawBody.cost) directory slack,
              True

/-- **The E21 actual-body certificate**: the pair
`FirstActualBodiesAt21 ∧ NonemptyActualBodiesAt21` at the pinned E20 image. -/
def ActualBodiesAt21 (queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  FirstActualBodiesAt21 queries C₀ k s σ ops (w := w) ∧
    NonemptyActualBodiesAt21 queries C₀ k s σ ops (w := w)

end Wave28Repair

end DynApproxIdx.Main


