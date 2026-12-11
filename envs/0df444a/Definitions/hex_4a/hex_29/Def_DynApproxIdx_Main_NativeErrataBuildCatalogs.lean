-- Prove2me | Definitions.hex_4a.hex_29.Def_DynApproxIdx_Main_NativeErrataBuildCatalogs
-- name    : DynApproxIdx_Main_NativeErrataBuildCatalogs
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:57:20.456957+00:00
-- url     : https://prove2.me/theorems/4a2970e2-b27b-5749-924d-0fdf84ddd9d2
-- title:
--   Run the fixed native recursive errata catalog builder
-- statement:
--   The physical depth-first dispatcher uses concrete terminal publication, budget conversion and internal family programs and follows the exact prepared catalog order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d7.hex_1a.Def_DynApproxIdx_Main_NativeErrataFamilyTask
import Definitions.hex_54.hex_63.Def_DynApproxIdx_Main_NativeErrataTerminalTask
import Definitions.hex_33.hex_e0.Def_DynApproxIdx_Main_NativeErrataRunCatalogStack

namespace DynApproxIdx.Main.NativeErrataBuildCatalogs
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeErrataCatalogTasks (Task)
open NativeErrataPruneCatalogTasks (prune active)
open NativeErrataTaskStackIO (slot layout fields)
open NativeErrataResidentTaskStack (Resident Stored descriptor)
open NativeErrataFamilyTask (Plan)
open NativeErrataRunCatalogStack (logical pending Trace)
open NativeErrataPreparedFamilyRoot (Image)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeSortAndInstallTerminal (Parameters)
open NativeMergeCatalog (Model)
open GroupRouting (Piece)

def program (back edit : Bool) (p : Plan) (cmp : Cmd) := NativeErrataRunCatalogStack.program edit
  (NativeErrataTerminalTask.sorted cmp) NativeErrataTerminalTask.raw (NativeErrataFamilyTask.program back edit p cmp)

abbrev Invariant := List (List ErrataBuckets.Entry)→List Resident→NatState→Prop
def target (edit : Bool) (I : Invariant) (done : List (List ErrataBuckets.Entry)) (rest : List Resident) (t : Task) :=
  I (done++(prune edit t).1) rest

def convert (edit : Bool) (table k reach : ℕ) (rows : List ErrataBuckets.Entry) : Resident :=
  ⟨.layer k (reach+(if edit then 1 else 0)) reach rows,table⟩

def SortedCase (back edit : Bool) (p : Plan) (cmp : Cmd) (base : ℕ) (I : Invariant) (done : List (List ErrataBuckets.Entry))
    (rest : List Resident) (table reach : ℕ) (rows : List ErrataBuckets.Entry) (s : NatState) : Prop :=
  ∃ (src dst root : ℕ) (m : Model) (a : Parameters) (refs : List ℕ) (decode : ℕ→Entry),
    m.compare=cmp ∧ NativeBuildTerminalCatalog.abstractEntries back (refs.map decode)=rows ∧
    NativeErrataTerminalTask.SortedInput back p.root.σ p.root.frame base rest.length table src dst root m a
      done.flatten refs decode (target edit I done rest (.root 0 reach rows)) s

def RawCase (back edit : Bool) (p : Plan) (base : ℕ) (I : Invariant) (done : List (List ErrataBuckets.Entry))
    (rest : List Resident) (table budget lower : ℕ) (rows : List ErrataBuckets.Entry) (s : NatState) : Prop :=
  ∃ (root : ℕ) (a : Parameters) (xs : List Entry),
    NativeBuildTerminalCatalog.abstractEntries back xs=rows ∧
    NativeErrataTerminalTask.RawInput back (cap p.root.σ) p.root.frame base rest.length table root a done.flatten xs
      (target edit I done rest (.layer budget lower 0 rows)) s

def FamilyCase (back edit : Bool) (p : Plan) (cmp : Cmd) (base : ℕ) (I : Invariant)
    (done : List (List ErrataBuckets.Entry)) (rest : List Resident) (table budget lower reach : ℕ)
    (rows : List ErrataBuckets.Entry) (s : NatState) : Prop :=
  ∃ (q : Plan) (lex : Model) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (xs : List Entry) (decode : ℕ→Key)
    (h : Header) (dbs : ∀ {u},Image back q.root (xs.map Entry.key) u→List (List Entry))
    (V : ∀u,Image back q.root (xs.map Entry.key) u→NatState→Prop)
    (A B : List Piece→NatState→Prop) (C : ℕ→NatState→Prop) (a : Parameters) (queueAt : ℕ→ℕ) (costs : List ℕ)
    (O : List (List ErrataBuckets.Entry)→NatState→Prop),
    q.root.σ=p.root.σ ∧ q.root.frame=p.root.frame ∧ q.root.table=table ∧ q.root.spill=p.root.spill ∧ q.suffix.spill=p.suffix.spill ∧
    lex.compare=cmp ∧ NativeBuildTerminalCatalog.abstractEntries back xs=rows ∧
    NativeErrataFamilyTask.Input back edit q lex name inv xs decode h (@dbs) V A B C a done.flatten base budget lower reach rest
      queueAt costs O s ∧
    ∀children d,let expected:=prune edit (.layer budget lower (reach+1) rows)
      layout base (children++rest).length p.root.frame d → Stored base d (children++rest) → logical children=expected.2 →
      O expected.1 d → I (done++expected.1) (children++rest) d

def RequeueCase (edit : Bool) (p : Plan) (base : ℕ) (I : Invariant) (done : List (List ErrataBuckets.Entry))
    (rest : List Resident) (table budget reach : ℕ) (rows : List ErrataBuckets.Entry) (s : NatState) : Prop :=
  active (.root (budget+1) reach rows)=true ∧ slot base (rest.length+1)<cap p.root.σ ∧
  budget+1<cap p.root.σ ∧ reach+1<cap p.root.σ ∧ table<cap p.root.σ ∧ rows.length<cap p.root.σ ∧
  ∀d,layout base (rest.length+1) p.root.frame d →
    wordsAt d.mem (slot base rest.length) (descriptor (convert edit table budget reach rows)).words →
    (∀j,128 ≤ j → (j < slot base rest.length ∨ slot base (rest.length+1)≤j) → d.mem j=s.mem j) →
    I (done++(prune edit (.root (budget+1) reach rows)).1) (convert edit table budget reach rows::rest) d

def Cases (back edit : Bool) (p : Plan) (cmp : Cmd) (base : ℕ) (I : Invariant) (done : List (List ErrataBuckets.Entry))
    (rest : List Resident) (x : Resident) (s : NatState) : Prop :=
  match x.task with
  | .root 0 reach rows => SortedCase back edit p cmp base I done rest x.table reach rows s
  | .root (k+1) reach rows => RequeueCase edit p base I done rest x.table k reach rows s
  | .layer k lower 0 rows => RawCase back edit p base I done rest x.table k lower rows s
  | .layer k lower (reach+1) rows => FamilyCase back edit p cmp base I done rest x.table k lower reach rows s

structure Input (back edit : Bool) (p : Plan) (cmp : Cmd) (base : ℕ) (I : Invariant)
    (done : List (List ErrataBuckets.Entry)) (stack : List Resident) (s : NatState) : Prop where
  lower : 128 ≤ base
  frameFit : p.root.frame<cap p.root.σ
  invariant : I done stack s
  active : ∀x∈stack,NativeErrataPruneCatalogTasks.active x.task=true
  memory : ∀ds xs u,I ds xs u → layout base xs.length p.root.frame u ∧ Stored base u xs ∧ slot base xs.length<cap p.root.σ ∧
    ∀x∈xs,∀v∈(descriptor x).words,v<cap p.root.σ
  afterPop : ∀ds x xs u v,I ds (x::xs) u →
    layout base xs.length p.root.frame v → Stored base v xs → fields.map v.mem=(descriptor x).words →
    v.input=u.input → v.output=u.output → (∀j,128 ≤ j → v.mem j=u.mem j) →
    Cases back edit p cmp base I ds xs x v

def Spec : Prop :=
  (∀ (back edit : Bool) (p : Plan) (cmp : Cmd) (base : ℕ) (I : Invariant)
    (done : List (List ErrataBuckets.Entry)) (stack : List Resident) (s : NatState),
    Input back edit p cmp base I done stack s →
    ∃ (d : NatState) (trace : List (Resident×ℕ)),
      BEval (cap p.root.σ) (program back edit p cmp) s ((trace.map (fun x=>13+x.2)).sum+1) d ∧
      Trace edit stack trace ∧ trace.length≤NativeErrataCatalogStack.potential edit (logical stack) ∧
      I (done++pending edit stack) [] d ∧ layout base 0 p.root.frame d ∧ d.input=s.input ∧ d.output=s.output) ∧
  ∀back edit p cmp,cmp.room→(program back edit p cmp).room
end DynApproxIdx.Main.NativeErrataBuildCatalogs


