-- Prove2me | Definitions.hex_7c.hex_02.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeSnapshot
-- name    : DynApproxIdx_Main_NativeGoodPreparedContextEdgeSnapshot
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T12:56:28.543397+00:00
-- url     : https://prove2.me/theorems/7c02be73-e1b8-5b5e-b291-b7b15266e484
-- title:
--   Per-level vocabulary snapshots provide globally indexed parse-context edges
-- statement:
--   Each parse level has a modeled vocabulary snapshot that is a prefix of the current global vocabulary. For edge identifiers selected using that level’s canonical decoder and namer, the selected symbol therefore remains at the same identifier in the global vocabulary. This connects parse-level snapshots to the prepared patch edge layout.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217. Fixed-scale parse-level update construction and the maintained append-only symbol vocabulary.

import Definitions.hex_62.hex_3f.Def_DynApproxIdx_Main_NativeParseLevelVocabularySnapshots
import Definitions.hex_c4.hex_69.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabulary

namespace DynApproxIdx.Main.NativeGoodPreparedContextEdgeSnapshot
open NativeParseLevelVocabularySnapshots NativeGoodPreparedContextEdgeVocabulary
open NativeFaithfulExtend NativeEditFringes DualPatchFringes NativeRunBoundaries

/-- A per-level vocabulary snapshot models the parse table and is a prefix of the current global
vocabulary. Therefore an edge identifier selected using that level's canonical decoder and
namer also indexes the same symbol in the global vocabulary. -/
def Spec : Prop :=
  ∀ (H : ℕ) (xs : ℕ → OrderedNameTable.Table)
    (snapshots : ℕ → List ParseSymbol) (global : List ParseSymbol)
    (j : ℕ) (op : FragmentPass) (decode : ℕ → ParseSymbol)
    (name : ParseSymbol → ℕ) (i id : ℕ),
    NativeParseLevelVocabularySnapshots.Holds H xs snapshots global → j < H →
    decode = NativeFaithfulExtend.vocDec (snapshots j) →
    name = NativeFaithfulExtend.vocName (snapshots j) →
    id ∈ one (NativeEditFringes.left op name
      ((NativeEditFringes.sequence decode (DualPatchFringes.form (xs j))).take i)) ++
      one (NativeEditFringes.right op name
      ((NativeEditFringes.sequence decode (DualPatchFringes.form (xs j))).drop i)) →
    ∃ z, global[id]? = some z

end DynApproxIdx.Main.NativeGoodPreparedContextEdgeSnapshot


