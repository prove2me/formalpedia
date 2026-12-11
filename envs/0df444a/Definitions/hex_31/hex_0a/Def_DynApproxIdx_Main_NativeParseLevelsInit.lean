-- Prove2me | Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit
-- name    : DynApproxIdx_Main_NativeParseLevelsInit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:17:10.631762+00:00
-- url     : https://prove2.me/theorems/310aaa5f-8a4c-54d7-9bba-173b8b35af39
-- title:
--   The persistent parse after initialization
-- statement:
--   After the fixed-scale initialization on zero memory, with run passes at even levels and half passes at odd levels, the persistent parse of the empty text holds with the standard measured arenas (run companion plane at U, half companion plane at 34U), the initial pass rows, empty dictionaries and no placed records, provided the arenas fit below the word range.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_f0.hex_2d.Def_DynApproxIdx_Main_NativeParseLevels

namespace DynApproxIdx.Main.NativeParseLevelsInit
open FixedScaleController DirectoryParseRepair NativeNumericFormation
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable
open NativeParseLevels (Image)

/-- The standard measured arenas: records below `U`, the run companion plane at `U`, the half
companion plane at `34U`, and a shared jobs region. -/
def arenas (R B jobs U H : ℕ) : Pass → Arena
  | .runs => ⟨R,B,U,U,jobs,H⟩
  | .pairs => ⟨R,B,U,34*U,jobs,H⟩

/-- The pass rows written by initialization: run rows at even levels, half rows at odd levels. -/
def rows (U : ℕ) (j : ℕ) : PassRow := if j%2=0 then emptyRun U else emptyHalf U (j/2)

/-- After initialization on zero memory, the persistent parse of the empty text holds with the
standard arenas, empty dictionaries and no placed records, provided the arenas fit below `R`. -/
def Spec : Prop :=
  ∀ (b power k s : ℕ) (before after : NatState) (R B jobs : ℕ) (ops : ℕ → FragmentPass)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ),
    let U:=arenaSize b power s
    let H:=levels b s
    Initialized b power k s before after → (∀ i,before.mem i=0) →
    (∀ j,NativeParseInfo.kind (ops j)=if j%2=0 then .runs else .pairs) →
    B < R → 128 ≤ U → 66*U+32 ≤ jobs → jobs+U+1 < R → H+1 < R → firstSource b s ≤ U → (71+H)*U < R →
    Image ops (arenas R B jobs U H) directory H (firstSource b s) U (rows U) (fun _=>none) (fun _=>∅) decs names after
end DynApproxIdx.Main.NativeParseLevelsInit


