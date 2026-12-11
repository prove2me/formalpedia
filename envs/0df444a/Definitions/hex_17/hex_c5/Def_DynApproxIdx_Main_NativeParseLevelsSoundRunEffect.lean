-- Prove2me | Definitions.hex_17.hex_c5.Def_DynApproxIdx_Main_NativeParseLevelsSoundRunEffect
-- name    : DynApproxIdx_Main_NativeParseLevelsSoundRunEffect
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T16:01:24.108253+00:00
-- url     : https://prove2.me/theorems/17c5c9f9-39fa-5df0-9e30-4f2bd841ad5e
-- title:
--   Soundness preservation through the real directory runner
-- statement:
--   A selected edit pass carries the persistent parse image and soundness of every stored parse tree through the actual directory runner, when its plan reads the tree stored at that pass and its layout certificate holds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_08.hex_15.Def_DynApproxIdx_Main_NativeParseLevelsRunEffect
import Definitions.hex_c2.hex_bd.Def_DynApproxIdx_Main_NativeParseLevelsSoundAdvance

namespace DynApproxIdx.Main.NativeParseLevelsSoundRunEffect
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativePermanentSideArguments NativeExecuteEditLayer NativeExecuteEditLayerFramed NativeEditLayerBridge
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsSound NativeRunEditDirectoryOrigin
open NativeParseLevelsRunEffect
open NativeRunEditDirectory NativePermanentSideArguments Classical
open NativeLazyParseSide NativeAllQuerySides

/-- A real directory-pass effect advances the parse image while retaining soundness at every
level, provided the selected plan reads the tree stored at its pass. -/
def Spec : Prop :=
  ∀ (w : ℕ) (K : Context w) (N : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
    (c d : Config w) (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (j hi : ℕ) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ),
    ImageWithSound ops arenas D H p.current.top U rows xs dones decs names
      (TemporarySideJournal.observe c) → j < H →
    Layout K N p W cache c ops arenas D H U rows xs dones decs names j hi dec name →
    p.current.original = xs j →
    NativeRunEditDirectoryOrigin.Effect K N p W cache c d →
    ∃ (scan execution wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol)
      (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
      scan ≤ NativeSelectEditPass.budget ∧
      Outcome N (NativeEditDirectoryStep.bodyAt K.pc p.op) p W cache K.P K.ω
        (run K.P K.ω c scan) execution wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
      Frame p W cache K.ω (run K.P K.ω c scan) u v so sn L' L'' beforeCommit ∧
      ImageWithSound ops arenas D H (p.current.top+wo+wn+words) U
        (Function.update rows j (NativeParseLevelsAdvance.repairedRow (rows j) (commitOut.mem 54)
          (p.update wo wn).result))
        (Function.update xs j (p.update wo wn).result)
        (Function.update dones (NativeParseInfo.kind (ops j)) done)
        (Function.update decs j dec) (Function.update names j name)
        (TemporarySideJournal.observe d) ∧
      ∀ mo, highReady (minSource D H)
        (Function.update dones (NativeParseInfo.kind (ops j)) done mo)
end DynApproxIdx.Main.NativeParseLevelsSoundRunEffect


