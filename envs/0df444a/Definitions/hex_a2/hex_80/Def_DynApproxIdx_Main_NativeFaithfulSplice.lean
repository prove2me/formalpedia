-- Prove2me | Definitions.hex_a2.hex_80.Def_DynApproxIdx_Main_NativeFaithfulSplice
-- name    : DynApproxIdx_Main_NativeFaithfulSplice
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:13:15.367335+00:00
-- url     : https://prove2.me/theorems/a2806734-c8d6-53c9-a8ba-843a16159359
-- title:
--   Splicing faithful entries keeps faithful parse contexts
-- statement:
--   If a sound dictionary and a sound replacement both consist of faithful entries, then every splice of the replacement into the dictionary has faithful parse contexts.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_0b.hex_0f.Def_DynApproxIdx_Main_NativeFaithfulEntries

namespace DynApproxIdx.Main.NativeFaithfulSplice
open NativeFaithfulEntries (leafOK)
open MeasuredSequence (Sound splice flatten)
open OrderedNameTable (orderOps)

/-- Splicing faithful entries into a sound faithful dictionary keeps its parse contexts faithful. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) (orig new : OrderedNameTable.Table) (cut remove : ℕ),
    Sound orderOps orig → Sound orderOps new →
    (∀ e∈flatten orig,leafOK op dec name e) → (∀ e∈flatten new,leafOK op dec name e) →
    ∀ t∈splice orderOps orig cut remove new,PreparedParseContexts.faithful op dec name (SignatureArena.encode t)
end DynApproxIdx.Main.NativeFaithfulSplice


