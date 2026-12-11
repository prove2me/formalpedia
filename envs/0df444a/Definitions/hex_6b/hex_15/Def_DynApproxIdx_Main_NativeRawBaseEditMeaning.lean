-- Prove2me | Definitions.hex_6b.hex_15.Def_DynApproxIdx_Main_NativeRawBaseEditMeaning
-- name    : DynApproxIdx_Main_NativeRawBaseEditMeaning
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:48:38.802076+00:00
-- url     : https://prove2.me/theorems/6b150911-2304-5cd7-ac61-cbd03c92b01e
-- title:
--   Identify the raw text represented by the native base splice
-- statement:
--   The persistent raw base tree still spells the exact edited text after inserting an interned letter or deleting the selected ordinal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_3d.hex_24.Def_DynApproxIdx_Main_NativeLetterIngress

namespace DynApproxIdx.Main.NativeRawBaseEditMeaning
open MeasuredSequence OrderedNameTable SignatureArena
open NativeLetterIngress (Edit entries)
open NumericParsePass (spells)

def replacement (e : Edit) (id : ℕ) : Table :=
  match e with
  | .insertion a => some (.leaf (.letter a,id) (orderOps.single (.letter a,id)))
  | .deletion => none

def edited (e : Edit) (old : Table) (i id : ℕ) := splice orderOps old i e.oldLength (replacement e id)
def named (e : Edit) (L : List ParseSymbol) (id : ℕ) : Prop :=
  match e with
  | .insertion a => L[id]?=some (.letter a)
  | .deletion => True

def Spec : Prop :=
  ∀ (old : Table) (L L' : List ParseSymbol) (T : List ℕ) (e : Edit) (i id : ℕ),
    Sound orderOps old → L <+: L' → named e L' id →
    spells L ((entries (old.map encode)).map Prod.snd) (T.map ParseSymbol.letter) →
    Sound orderOps (replacement e id) ∧ Sound orderOps (edited e old i id) ∧
    spells L' ((entries ((edited e old i id).map encode)).map Prod.snd) (((e.operation i).apply T).map ParseSymbol.letter)
end DynApproxIdx.Main.NativeRawBaseEditMeaning


