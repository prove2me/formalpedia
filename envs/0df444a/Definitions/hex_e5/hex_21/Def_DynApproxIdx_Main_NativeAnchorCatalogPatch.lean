-- Prove2me | Definitions.hex_e5.hex_21.Def_DynApproxIdx_Main_NativeAnchorCatalogPatch
-- name    : DynApproxIdx_Main_NativeAnchorCatalogPatch
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T08:41:08.205464+00:00
-- url     : https://prove2.me/theorems/e52106d7-dba5-548d-97f8-8f7478ea53c8
-- title:
--   Native sparse catalog splice with immutable anchor keys
-- statement:
--   A bounded run-row splice refreshes the edited rows and their neighboring bands. The numeric catalog records are stored in three-word slots addressed by immutable run identifiers and child offsets. A fixed command consumes a prepared address/value bank to apply the patch.
-- source:
--   Auxiliary word-RAM lemma for DynApproxIdx.Main.fixed_scale_anchor_ram (https://prove2.me/theorems/8f1219d4-5116-58eb-a264-74f2dd6069f4).

import Definitions.hex_fc.hex_0c.Def_DynApproxIdx_Main_IndexedAnchorRows
import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation
import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink

namespace DynApproxIdx.Main.NativeAnchorCatalogPatch.CatalogSplice

variable {Row Record : Type}

abbrev Emit (Row Record : Type) := List Row → Row → List Row → List Record

def takeLast (rows : List Row) (reach : ℕ) := (rows.reverse.take reach).reverse

def chunk (emit : Emit Row Record) (reach : ℕ) (past : List Row) :
    List Row → List Row → List Record
  | [], _ => []
  | row :: rows, future =>
    emit (takeLast past reach) row ((rows ++ future).take reach) ++
      chunk emit reach (past ++ [row]) rows future

def refresh (emit : Emit Row Record) (reach : ℕ) (pre replacement post : List Row) : List Record :=
  let cut := pre.length - reach
  chunk emit reach (takeLast (pre.take cut) reach)
    (pre.drop cut ++ replacement ++ post.take reach) ((post.drop reach).take reach)

def refreshFromBands (emit : Emit Row Record) (reach : ℕ) (leftRev replacement right : List Row) : List Record :=
  chunk emit reach ((leftRev.drop reach).take reach).reverse
    ((leftRev.take reach).reverse ++ replacement ++ right.take reach)
    ((right.drop reach).take reach)

end DynApproxIdx.Main.NativeAnchorCatalogPatch.CatalogSplice

namespace DynApproxIdx.Main.NativeAnchorCatalogPatch.Indexed

open AnchorCatalog (offsets)
open CatalogSplice (chunk refresh refreshFromBands)
open IndexedAnchorRows (NumericRow)

structure Row where
  id : ℕ
  item : NumericRow

abbrev Key := ℕ × ℕ

structure Record where
  key : Key
  left : ℕ
  right : ℕ

def widths (rows : List Row) : ℕ := IndexedAnchorRows.weight (rows.map Row.item)

def rowRecords (alpha : ℕ) (left : List Row) (r : Row) (right : List Row) : List Record :=
  (offsets r.item.1 alpha).map fun i =>
    ⟨(r.id, i), widths left + (i + 1) * r.item.2,
      (r.item.1 - (i + 1)) * r.item.2 + widths right⟩

def records (alpha reach : ℕ) (rows : List Row) : List Record :=
  chunk (rowRecords alpha) reach [] rows []

def changed (alpha reach : ℕ) (leftNearRev patch rightNear : List Row) : List Record :=
  refreshFromBands (rowRecords alpha) reach leftNearRev patch rightNear

abbrev Write := ℕ × ℕ

def slot (base : ℕ) (key : Key) := base + 3 * Nat.pair key.1 key.2

def store (base : ℕ) (live : Bool) (r : Record) : List Write :=
  let addr := slot base r.key
  if live then [(addr, 1), (addr + 1, r.left), (addr + 2, r.right)]
  else [(addr, 0), (addr + 1, 0), (addr + 2, 0)]

def patchWrites (base : ℕ) (oldRecords newRecords : List Record) : List Write :=
  oldRecords.flatMap (store base false) ++ newRecords.flatMap (store base true)

def writeCells (mem : ℕ → ℕ) (writes : List Write) : ℕ → ℕ :=
  writes.foldl (fun heap w => Function.update heap w.1 w.2) mem

end DynApproxIdx.Main.NativeAnchorCatalogPatch.Indexed

namespace DynApproxIdx.Main.NativeAnchorCatalogPatch

open DynBrooks Indexed RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def destination := Expr.load (reg 60)

def payload := Expr.load (reg 60 + 1)

def jobStep := Cmd.seq (.store destination payload) (.set 60 (reg 60 + 2))

def program := Cmd.whileLt (reg 60) (reg 61) jobStep

def prepared (jobs : List Write) : List ℕ := jobs.flatMap fun j => [j.1, j.2]

def jobsAt (memory : ℕ → ℕ) : ℕ → List Write → Prop
  | _, [] => True
  | p, j :: rest => memory p = j.1 ∧ memory (p + 1) = j.2 ∧ jobsAt memory (p + 2) rest

def Fits (R bank limit : ℕ) (jobs : List Write) : Prop :=
  ∀ j ∈ jobs, 128 ≤ j.1 ∧ j.1 < R ∧ j.2 < R ∧ (j.1 < bank ∨ limit ≤ j.1)

def Spec : Prop :=
  ∀ (σ w bank limit pc base alpha reach : ℕ) (pre old new post : List Row)
    (s : NatState) (P : Program) (η : ℕ → BitVec w) (c : Config w)
    (wide : (8*(program.degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (entry : c.pc = pc) (code : At P pc (program.emit.code pc)) (matched : Matches s (view c))
    (bankLo : 128 ≤ bank) (baseLo : 128 ≤ base) (endFit : limit < cap σ)
    (cursor : s.mem 60 = bank) (ending : s.mem 61 = limit)
    (oldUnique : ((pre ++ old ++ post).map Row.id).Nodup)
    (newUnique : ((pre ++ new ++ post).map Row.id).Nodup),
    let nearLeft := pre.reverse.take (2 * reach)
    let nearRight := post.take (2 * reach)
    let removed := changed alpha reach nearLeft old nearRight
    let inserted := changed alpha reach nearLeft new nearRight
    let jobs := patchWrites base removed inserted
    NativeNumericFormation.wordsAt s.mem bank (prepared jobs) →
    Fits (cap σ) bank limit jobs → bank + 2 * jobs.length = limit →
    ∃ ticks, ticks ≤ (program.emit.size + 2) *
        (9 * ((old.length + new.length + 4 * reach) * (2 * (alpha + 1))) + 1) ∧
      let d := run P η c ticks
      d.pc = pc + program.emit.size ∧ (d.mem 60).toNat = limit ∧
      d.input = c.input ∧ d.output = c.output ∧
      (∀ j, 128 ≤ j → (d.mem j).toNat = writeCells s.mem jobs j) ∧
      (∀ key : Key, key.1 ∈ (pre.take (pre.length - reach) ++ post.drop reach).map Row.id →
        ∀ f < 3, d.mem (slot base key + f) = c.mem (slot base key + f)) ∧
      (∀ j < ticks, pc ≤ (run P η c j).pc ∧ (run P η c j).pc < pc + program.emit.size ∧
        ¬ IsCompleted P (run P η c j)) ∧
      ∀ j ≤ ticks, (run P η c j).coinPos = c.coinPos ∧ usedCells (run P η c j) ≤ usedCells c + j

end DynApproxIdx.Main.NativeAnchorCatalogPatch


