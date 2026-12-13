-- Prove2me | Definitions.hex_e3.hex_55.Def_DynApproxIdx_Main_NativeParseLevelsReferenceBounds
-- name    : DynApproxIdx_Main_NativeParseLevelsReferenceBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T13:42:46.689588+00:00
-- url     : https://prove2.me/theorems/e3553769-a0bf-521d-b0d8-e7dcf002d2f9
-- title:
--   The append-only vocabulary reference bounds persist across parse-level replacement
-- statement:
--   Suppose every stored parse level refers only to identifiers in a shared vocabulary. If the vocabulary is extended by appending symbols and one replaced level uses only IDs in the extended vocabulary, then every level still uses only valid IDs afterward.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_f0.hex_2d.Def_DynApproxIdx_Main_NativeParseLevels

namespace DynApproxIdx.Main.NativeParseLevelsReferenceBounds
open MeasuredSequence OrderedNameTable

/-- Every symbol ID referenced by every stored parse level indexes the current append-only
global vocabulary. -/
def Holds (H : ℕ) (xs : ℕ → Table) (global : List ParseSymbol) : Prop :=
  ∀ j, j < H → ∀ e ∈ flatten (xs j), e.2 < global.length

def EmptySpec : Prop :=
  ∀ (H : ℕ) (global : List ParseSymbol), Holds H (fun _ => none) global

/-- An append-only global extension preserves the per-level reference bounds when one level is
replaced by a table whose references are already bounded in the new vocabulary. -/
def AdvanceSpec : Prop :=
  ∀ (H : ℕ) (xs : ℕ → Table) (global global' : List ParseSymbol)
    (j : ℕ) (x' : Table),
    Holds H xs global →
    j < H →
    global <+: global' →
    (∀ e ∈ flatten x', e.2 < global'.length) →
    Holds H (Function.update xs j x') global'

end DynApproxIdx.Main.NativeParseLevelsReferenceBounds


