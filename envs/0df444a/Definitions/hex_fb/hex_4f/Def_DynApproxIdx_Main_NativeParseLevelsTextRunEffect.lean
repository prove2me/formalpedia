-- Prove2me | Definitions.hex_fb.hex_4f.Def_DynApproxIdx_Main_NativeParseLevelsTextRunEffect
-- name    : DynApproxIdx_Main_NativeParseLevelsTextRunEffect
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T03:31:21.823885+00:00
-- url     : https://prove2.me/theorems/fb4ff658-f6de-53b6-9745-b31cef678b23
-- title:
--   Combine a real directory edit effect with the parse text invariant
-- statement:
--   Given a sound layered parse image and an aligned edit plan whose actual directory runner executes, the post-edit persistent image remains sound and the selected measured parse tree spells the edited text.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_17.hex_c5.Def_DynApproxIdx_Main_NativeParseLevelsSoundRunEffect
import Definitions.hex_27.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsTextLift

namespace DynApproxIdx.Main.NativeParseLevelsTextRunEffect
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativePermanentSideArguments NativeExecuteEditLayer NativeExecuteEditLayerFramed
open NativeParseLevels NativeParseLevelsSoundAdvance NativeParseLevelsSoundRunEffect NativeParseLevelsRunEffect
open NativeRunEditDirectory NativeRunEditDirectoryOrigin NativeEditLayerMeaning
open NativeParseLevelsTextLift NativeParseInfo NativeNumericFormation NativeMeasuredSplice
open OrderedNameTable MeasuredParseEndpoints MeasuredSequence
open NativeLazyParseSide (Cache)
open LocalParseSplice (applies)
open Classical

/-- The actual directory-runner effect advances both the persistent image and
the selected level's represented token sequence. -/
def Spec : Prop :=
  ∀ (w : ℕ) (K : Context w) (N : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
    (c d : Config w) (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (j hi : ℕ) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (edit : LocalParseSplice.Patch) (before after : List ParseSymbol),
    ImageWithSound ops arenas D H p.current.top U rows xs dones decs names
      (TemporarySideJournal.observe c) →
    j < H → p.op = ops j → p.current.original = xs j → p.decode = decs j →
    Aligned p edit → applies edit before after →
    flatten (asMeasured p p.current.original) = before →
    Layout K N p W cache c ops arenas D H U rows xs dones decs names j hi dec name →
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
      (∀ mo, highReady (minSource D H)
        (Function.update dones (NativeParseInfo.kind (ops j)) done mo)) ∧
      flatten (asMeasured p (p.update wo wn).result) = after

end DynApproxIdx.Main.NativeParseLevelsTextRunEffect


