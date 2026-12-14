-- Prove2me | Definitions.hex_57.hex_9d.Def_DynApproxIdx_Main_ActualBodies19
-- name    : DynApproxIdx_Main_ActualBodies19
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T15:46:57.813821+00:00
-- url     : https://prove2.me/theorems/579dac98-1699-556a-9041-ecf82b2063a0
-- title:
--   Edit-body certificate at the repaired E19 layer: first/non-empty branches and the clock/space reserve
-- statement:
--   The repaired edit-body certificate of the fixed-scale word-RAM machine of Theorem 1.1: the first-edit and non-empty branches, the clock/space directory reserve (the step limit charged to the clock, the step limit and cell slack to the space budget) and the counted-cell bound kept where it is meaningful.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3.2 and 8-9, Appendix B; constants and field shapes from the machine-checked clock and budget audits (waves 21-24).

import Definitions.hex_55.hex_9b.Def_DynApproxIdx_Main_ActualBodies18
import Definitions.hex_e0.hex_b5.Def_DynApproxIdx_Main_D02Assembly19At

set_option autoImplicit false

/-!
# The E19 actual-body certificate: the directory reserve repaired

`ActualBodiesAt17` / `ActualBodiesAt18` end with one numerical conjunct,

```
directory + slack ≤ nativeDirectoryEnvelope17 s ,
```

and wave 23 proved (`.ultramath/smxnayh59/m3/o/Envelope22.lean`; record
`results/FINDING-24.md`) that this conjunct **mixes a step limit with a cell
allowance**: `directory` is `EditBodySlack.limit`, a *step* limit that the body
also re-uses as a cell allowance (`stepwise_space`), `slack` is a *cell* slack,
and `nativeDirectoryEnvelope17 s = 35 · hierarchyRelayAllowance (levels 0 s)` is
a *cell* count.  The only published supplier of the directory body certifies its
step count at the walk fuel `dirFuel (levels 0 s)`, which exceeds that envelope
by a factor of at least `75 000 000` at every `s ≥ 2`
(`envelope_mul_le_dirFuel`) and fails the conjunct outright at `s = 2`
(`probe_old_conjunct_fails`).  So the field as stated there is not a resource
bound that any construction can meet; it is a shape defect, and the certificates
`ActualBodiesAt17`/`18` are uninhabitable by the published machinery.

This file is the repaired certificate.  The single numerical field is now
`DirectoryReserve19`, which states the two obligations **separately, and each
against the budget of the same kind**:

* `directoryClockSlot K directory k s σ` — the step limit, together with the
  edit's history growth and the `640` dispatch overhead, is inside the *step*
  budget `clockBudget K 4 k s = K · F · L⁴`;
* `directorySpaceSlot K directory slack k s σ` — the step limit plus the cell
  slack, together with the static cell allocation `allocation17 0 1 k s σ`, is
  inside the *cell* budget `spaceBudget K 4 k s = K · s · F · L⁴`.

The split is the point: a step count is funded by a step budget, and the cells a
step may allocate are funded by a cell budget.  The field deliberately still
mentions both numbers and both budgets, so it is still a residual — an
obligation on whoever constructs the bodies — and not a tautology.

Everything else is `ActualBodiesAt18` verbatim: the same installed program
`committedUpdates (startPc 0 1) combinedUpdateBody`, the same image
`finalUniformImage19` (`= finalUniformImage17`, definitionally), the same
`Live` witness, the same `cellsIn` bound at `growthBudget17`, the same prefix
limit, the same prefix/raw/directory bodies at the same three program counters.

## The count/index repair: the first edit is split off

Wave 24's m8 (`LengthObstruction.lean`, `.ultramath/smxneop7n/m8/`) found a
second, independent defect in the 17/18 certificate, and it is the one that
decides where the certificate is inhabited:

* `cellsIn (Function.update v.mem flagCell 1) (counted …) ≤ ↑(n * growthBudget17 …)`
  and `n < σ.length` are **jointly unsatisfiable at every one-operation
  workload**.  The certificate's own `Live` witness has `256 ≤ arenaSize 0 1 s`
  and `descriptor (arenaSize 0 1 s) + 6 ≤ inv`, which puts the flag cell
  (`flagCell = 140`) outside all three search windows, hence inside `counted`
  (`flagCell_mem_counted`); the flagged memory is nonzero there, so
  `1 ≤ cellsIn` (`one_le_cellsIn_update_flag`), so `1 ≤ n`, and `n < σ.length`
  gives `2 ≤ σ.length` (`two_le_length_of_fields`).

`RestrictedSeq 1 2 [Op.ins 0 0]` is a legal one-operation workload, so no
certificate with that pair can supply the edit contract there — the residual
quantifies over every `RestrictedSeq`, so the pair has to go.

The repair is the split m8 recommends and the wave-19 chain already uses: the
certificate is now the **conjunction of two branches**.

* `FirstActualBodiesAt19` — carries `editHistory σ i = []`, and has **no `n` at
  all** and no counted-cell conjunct.  At an empty edit history there is nothing
  to count, so the conjunct carried no content there; the occupied-cells bound
  that the room proof needs at the first edit comes from the image itself
  (`reachableCountingImage_usedCells_le`), not from the certificate.
* `NonemptyActualBodiesAt19` — carries `editHistory σ i ≠ []`, which forces
  `1 ≤ i` and hence, with `σ[i]? = some o`, `2 ≤ σ.length`
  (`Wave24Layer.two_le_length_of_editHistory_ne_nil`).  There the counting
  conjunct is meaningful and the pair `1 ≤ n`, `n < σ.length` is consistent, and
  is attained at `n = 1` (`Wave24Layer.probe_count_pair`).
* `ActualBodiesAt19` — their conjunction, which is what a body constructor
  supplies and what `editSupport19_of_actualBodies19` consumes; the port splits
  on `editHistory σ i = []` exactly as `SolEditSupport18At` already splits
  `FirstSlackBodyAt18` / `NonemptySlackBodyAt18`.

Both branches keep the repaired `DirectoryReserve19` field and every other field
of the 18 certificate unchanged, so `DirectoryReserve19` is untouched by this
second repair.

## Non-vacuity

`DirectoryReserve19` is satisfied by exactly the numbers the published directory
walk delivers.  With `directory := dirFuel (levels 0 s)`,
`slack := nativeDirectoryEnvelope17 s`, every `1 ≤ k`, every `RestrictedSeq k s σ`
and every `C₀`:

* the clock slot is `Envelope22.room_clock_pair18'`;
* the space slot is `Envelope22.allocation_add_reserve_le_space18_e3` (at the
  published space exponent `3`, hence also at `4`),

so `DirectoryReserve19 (countingK18 C₀) (dirFuel (levels 0 s))
(nativeDirectoryEnvelope17 s) k s σ` holds at every legal workload.  That is
`Wave24Layer.directoryReserve19_walkFuel` in
`.ultramath/smxneop7n/m1/src/Layer19.lean` (probe in closed numerals:
`directoryReserve19_probe_values`).  The same witness **violates** the old
conjunct (`probe_old_conjunct_fails` in `Envelope22.lean`), so the repair changes
the content of the field and is not a weakening to nothing; and the field is
*stronger* than wave 22's bare reserve
(`Wave24Layer.directoryReserve19_implies_reserve18`), which on its own is not
enough to fund the room (`Wave24Layer.bareReserve18_not_sufficient`).

Definitions only; no execution is asserted.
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

namespace Wave24Edit

/-- The **step** obligation of the repaired reserve: the directory walk's step
limit, plus the edit's history growth and the `640` of dispatch overhead, fits
the step budget `K·F·L⁴`.

`directory` is `EditBodySlack.limit`, i.e. a bound on a *cost*, so this is the
half against which it must be charged; `slack` does not occur on this side. -/
def directoryClockSlot (K : ℝ) (directory : ℕ) (k s : ℕ) (σ : List Op) : Prop :=
  ((Wave12Counting.growthBudget 0 1 k s σ + directory + 640 : ℕ) : ℝ) ≤
    clockBudget K 4 k s

/-- The **cell** obligation of the repaired reserve: the directory walk's step
limit (each of its steps may allocate one cell, `EditBodySlack.stepwise_space`),
plus its cell slack, plus the static allocation `allocation17`, fits the cell
budget `K·s·F·L⁴`. -/
def directorySpaceSlot (K : ℝ) (directory slack : ℕ) (k s : ℕ) (σ : List Op) : Prop :=
  ((allocation17 0 1 k s σ + (directory + slack) : ℕ) : ℝ) ≤
    spaceBudget K 4 k s

/-- The repaired numerical field of the edit certificate.  Replaces
`directory + slack ≤ nativeDirectoryEnvelope17 s`, which compared a step limit
with a `35`-fold cell allowance and is unsatisfiable at the walk fuel
(`Envelope22.envelope_mul_le_dirFuel`, `Envelope22.probe_old_conjunct_fails`).

The two conjuncts are `directoryClockSlot` (a step budget for a step limit) and
`directorySpaceSlot` (a cell budget for a step limit plus a cell slack), so the
step-vs-cell split that the old field conflated is explicit here.  The field
still carries both `directory` and `slack`, and both budgets, so it is a genuine
resource residual. -/
def DirectoryReserve19 (K : ℝ) (directory slack : ℕ) (k s : ℕ) (σ : List Op) : Prop :=
  directoryClockSlot K directory k s σ ∧ directorySpaceSlot K directory slack k s σ

/-- The **first-edit** certificate.  `ActualBodiesAt18` with the repaired directory
reserve and with the counted-cell conjunct and the index witness **removed**.

Why they are removed, not repaired: `ActualBodiesAt17`/`18` conclude, for one and the same
`n`, `cellsIn (flagged memory) (counted …) ≤ ↑(n * growthBudget17 …)` and `n < σ.length`.
Wave 24's m8 (`LengthObstruction.two_le_length_of_fields`) shows those two are jointly
unsatisfiable wherever the certificate applies: the certificate's own `Live` witness puts the
flag cell (`flagCell = 140`) inside `counted`, the flagged memory is nonzero there
(`one_le_cellsIn_update_flag`), so `1 ≤ n`, and `n < σ.length` forces **two** operations.
`RestrictedSeq 1 2 [Op.ins 0 0]` is a legal one-operation workload, so the pair has no
inhabitant there.

The split is the repair: at `editHistory σ i = []` there is no committed edit to count, so
the counting conjunct carries no content and is dropped here; it is kept, and meaningful, in
`NonemptyActualBodiesAt19`.  A first-edit certificate therefore needs no `n` at all. -/
def FirstActualBodiesAt19 (queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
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
    Invariant (finalUniformImage19 w k s σ ops η) σ k entry i v →
    (∀ κ pat, o ≠ .qry κ pat) → editHistory σ i = [] → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ (inv B top : ℕ) (t old : Table) (names : List ParseSymbol)
        (pre directory slack id : ℕ) (rawImage : Image w),
        NativeRejectedLive.Live (cap (scaleBound k s σ)) (arenaSize 0 1 s)
          inv B top t names old (textAt σ i)
          (NativeGoodPairedImage.state (Function.update v.mem flagCell 1)) ∧
        pre ≤ conditionalPrefixLimit ∧
        DirectoryReserve19 (countingK18 C₀) directory slack k s σ ∧
        ∃ preBody : EditPrefix R η u (rawPC upd) k (textAt σ i).length i pre,
          ∃ rawBody : EditBody R η rawImage σ k (directoryPC upd) i
            (run R η u preBody.cost)
            (bracketedEditLimit t old (editOfOp o)
              (FixedScaleInterface.updatePosition o) id),
            ∃ _directoryBody : EditBodySlack R η
              (finalUniformImage19 w k s σ ops η) σ k commit i
              (run R η (run R η u preBody.cost) rawBody.cost) directory slack,
              True

/-- The **nonempty-history** certificate: `ActualBodiesAt18` with the directory envelope
replaced by the repaired reserve, and with the hypothesis `editHistory σ i ≠ []` that makes
its counting conjunct inhabitable.

`editHistory σ i ≠ []` forces `1 ≤ i`, and `σ[i]? = some o` forces `i < σ.length`, so the
workload has at least two operations (`Wave24Layer.two_le_length_of_editHistory_ne_nil`) and
the pair `1 ≤ n`, `n < σ.length` — the pair m8's obstruction rules out at one operation —
is consistent, and is attained at `n = 1` (`Wave24Layer.probe_count_pair`). -/
def NonemptyActualBodiesAt19 (queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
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
    Invariant (finalUniformImage19 w k s σ ops η) σ k entry i v →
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
              (finalUniformImage19 w k s σ ops η) σ k commit i
              (run R η (run R η u preBody.cost) rawBody.cost) directory slack,
              True

/-- **The E19 actual-body certificate**: the pair
`FirstActualBodiesAt19 ∧ NonemptyActualBodiesAt19`.

This is the object a body constructor has to supply and the object
`editSupport19_of_actualBodies19` consumes.  It is the conjunction of the two
branches rather than one statement because the counting conjunct is only meaningful
on the nonempty branch; `Wave14FirstEdit.eq_zero_of_restricted_of_editHistory_eq_nil`
turns `editHistory σ i = []` into `i = 0`, so the two branches cover every index and
the port splits on `editHistory σ i = []` exactly as `SolEditSupport18At` already
splits `FirstSlackBodyAt18` / `NonemptySlackBodyAt18`. -/
def ActualBodiesAt19 (queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  FirstActualBodiesAt19 queries C₀ k s σ ops (w := w) ∧
    NonemptyActualBodiesAt19 queries C₀ k s σ ops (w := w)

end Wave24Edit

end DynApproxIdx.Main


