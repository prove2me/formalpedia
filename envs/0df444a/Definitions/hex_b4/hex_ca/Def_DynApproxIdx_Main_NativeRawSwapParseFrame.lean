-- Prove2me | Definitions.hex_b4.hex_ca.Def_DynApproxIdx_Main_NativeRawSwapParseFrame
-- name    : DynApproxIdx_Main_NativeRawSwapParseFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:45:32.689015+00:00
-- url     : https://prove2.me/theorems/b4ca9776-557c-593f-81ee-9d7efc502a5f
-- title:
--   Preservation of measured parse trees across a raw edit and header exchange
-- statement:
--   The measured parse image is preserved when the published directory rows, allocated source records and companion cells are kept. In particular a pair of reversible header exchanges surrounding a raw edit preserves the indexed fields and parse under the stated separation hypotheses. The temporary backup cells between the directory and first source may change.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_0a.hex_2c.Def_DynApproxIdx_Main_NativeRawHeaderSwap
import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_d3.hex_c2.Def_DynApproxIdx_Main_NativeParseLevelsFrame
import Definitions.hex_e9.hex_4d.Def_DynApproxIdx_Main_NativeRunRejectedEdit
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main.NativeRawSwapParseFrame
open DynBrooks RangeTree.RAM
open FixedScaleController (PassRow directory observe)
open NativeNumericFormation (Pass)
open NativeMeasuredSplice (Arena)
open NativeParseLevels (arenaAt)
open NativeParseLevelsNoLetter (ImageWithNoLetter)
open DirectoryParseRepair (highReady minSource)
open NativeRawHeaderSwap (base fields Swapped)
open NativeEnterRejectedMode (width middle descriptor)

/-- The directory, live source interval and companion records suffice.
The 32 words between the directory and the first possible source are free. -/
def Frame : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H start top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d : NatState),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    (∀ mo, highReady start (dones mo)) →
    (∀ j, D ≤ j → j < D+5*H → d.mem j = s.mem j) →
    (∀ j, start ≤ j → j < top → d.mem j = s.mem j) →
    (∀ l, l < H → ∀ q, q < (arenaAt ops arenas l).limit → ∀ i, i < 32 →
      d.mem (MeasuredSpliceCompanion.base (arenaAt ops arenas l).C q+i) =
        s.mem (MeasuredSpliceCompanion.base (arenaAt ops arenas l).C q+i)) →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names d

/-- The shared raw update can only change heap addresses above 160 in
the allocation area, width plane, scratch records and inverse vocabulary. -/
def Isolated (rawTop inv id lo hi : ℕ) := hi ≤ rawTop ∨ inv+id < lo

/-- The parse survives exchanging the two headers, editing the raw text and
exchanging them back. Both source and companion planes may be placed on
either side of the raw allocation. The raw length stays in the saved copy. -/
def AcrossEdit : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (H start top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (w rawU inv rawTop endAt id : ℕ)
    (s u v d : Config w),
    ImageWithNoLetter ops arenas directory H top U rows xs dones decs names (observe s) →
    (∀ mo, highReady start (dones mo)) →
    0 < H → minSource directory H ≤ start → base H + fields.length ≤ rawTop →
    rawTop ≤ width rawU → endAt ≤ width rawU → descriptor rawU+6 ≤ inv →
    Isolated rawTop inv id start top →
    (∀ l, l < H → let a := arenaAt ops arenas l
      Isolated rawTop inv id a.C (MeasuredSpliceCompanion.base a.C a.limit)) →
    Swapped H s.mem u.mem →
    (∀ j, 161 ≤ j →
      ¬ NativeRunRejectedEdit.writes (width rawU) inv (middle rawU) (descriptor rawU)
        rawTop endAt id j → v.mem j = u.mem j) →
    Swapped H v.mem d.mem →
    (∀ i (hi : i < fields.length), d.mem fields[i] = s.mem fields[i]) ∧
    (∀ i (hi : i < fields.length), d.mem (base H+i) = v.mem fields[i]) ∧
    (∀ j, start ≤ j → j < top → d.mem j = s.mem j) ∧
    ImageWithNoLetter ops arenas directory H top U rows xs dones decs names (observe d)

def Spec := Frame ∧ AcrossEdit

end DynApproxIdx.Main.NativeRawSwapParseFrame


