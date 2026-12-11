-- Prove2me | Definitions.hex_9a.hex_ad.Def_DynApproxIdx_Main_NativeFaithfulRows
-- name    : DynApproxIdx_Main_NativeFaithfulRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:13:52.405436+00:00
-- url     : https://prove2.me/theorems/9aadf173-741c-5b2d-b901-5a1cf9d28fc9
-- title:
--   The replacement dictionary built from emitted rows
-- statement:
--   The replacement dictionary built by prepending the entries of emitted rows is a sound measured sequence whose entries are exactly the entries of the rows in order; in particular it is faithful whenever every row's entry is.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_0b.hex_0f.Def_DynApproxIdx_Main_NativeFaithfulEntries
import Definitions.hex_c7.hex_98.Def_DynApproxIdx_Main_NativeReplacementTree

namespace DynApproxIdx.Main.NativeFaithfulRows
open NativeFaithfulEntries (leafOK)
open NativeReplacementTree (Row build entry)
open MeasuredSequence (Sound flatten)
open OrderedNameTable (orderOps)

/-- The replacement dictionary built from emitted rows is sound, lists exactly the rows'
entries, and is faithful whenever each row's entry is. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) (w : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row),
    Sound orderOps (build w side rs) ∧ flatten (build w side rs)=rs.map (entry w side) ∧
    ((∀ r∈rs,leafOK op dec name (entry w side r)) → ∀ e∈flatten (build w side rs),leafOK op dec name e)
end DynApproxIdx.Main.NativeFaithfulRows


