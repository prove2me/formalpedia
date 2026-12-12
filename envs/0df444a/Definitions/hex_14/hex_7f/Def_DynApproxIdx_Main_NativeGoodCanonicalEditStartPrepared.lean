-- Prove2me | Definitions.hex_14.hex_7f.Def_DynApproxIdx_Main_NativeGoodCanonicalEditStartPrepared
-- name    : DynApproxIdx_Main_NativeGoodCanonicalEditStartPrepared
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T12:15:27.300315+00:00
-- url     : https://prove2.me/theorems/147fc5e1-9df4-5bb8-80ef-d555b6067885
-- title:
--   Canonical level-zero window after concrete edit preparation
-- statement:
--   Starting from a live fallback image and a parse hierarchy whose level-zero names agree with the fallback vocabulary, the accepted good-edit ingress constructs its concrete prepared RAM buffers. The buffers encode exactly the old and new semantic level-zero windows, and the extended vocabulary preserves every existing parse identifier.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for DynApproxIdx.Main.theorem_1_1, composing good-mode edit ingress with the level-zero parse-name and semantic-window invariant.

import Definitions.hex_1b.hex_49.Def_DynApproxIdx_Main_NativeGoodCanonicalTextImage
import Definitions.hex_aa.hex_60.Def_DynApproxIdx_Main_NativeGoodEditStartPrepared

namespace DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared
open NativeGoodCanonicalTextImage NativeGoodTextImage
open NativeGoodPairedImage NativeParseLevelsNoLetter NativeGoodEditIngress NativeGoodEditStartPrepared
open NativeRejectedHardQuery NativeEnterRejectedMode NativeLetterIngress NativeStartEditDirectory
open NativeNumericFormation NativePatchRelay NativeEditFringes DualPatchFringes
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- The semantic level-zero windows and the concrete prepared buffers share the updated
canonical name map. -/
def WindowResult (ops : ℕ → FragmentPass) (ts : List ℕ)
    (L : List ParseSymbol) (parseNames : ℕ → ParseSymbol → ℕ)
    (e : NativeLetterIngress.Edit) (i bo bn : ℕ)
    (u d : RangeTree.RAM.NatState) (L' : List ParseSymbol) : Prop :=
  (∃ pre suf : List ParseSymbol,
    NativeGoodTextImage.levelText ops (ts.map ParseSymbol.letter) 0 =
      pre ++ List.replicate e.oldLength
        (ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)) ++ suf ∧
    NativeGoodTextImage.levelText ops (((e.operation i).apply ts).map ParseSymbol.letter) 0 =
      pre ++ List.replicate e.newLength
        (ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)) ++ suf) ∧
  ∃ name' : ParseSymbol → ℕ,
    (∀ x ∈ L, name' x = parseNames 0 x) ∧
    (∀ x ∈ L', name' x = L'.idxOf x) ∧
    (let char := ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)
     name' char = u.mem 56 ∧
     wordsAt d.mem bo
       (source (spelling L') (fun _ => false) (List.map name' (List.replicate e.oldLength char))) ∧
     wordsAt d.mem bn
       (source (spelling L') (fun _ => false) (List.map name' (List.replicate e.newLength char))) )

/-- Run the established good-edit ingress and prepared-window constructors from a live fallback
state while carrying the canonical parse-name correspondence. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : NativeNumericFormation.Pass → NativeMeasuredSplice.Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodPairedImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
      (dones : NativeNumericFormation.Pass → Finset ℕ)
      (decs : ℕ → ℕ → ParseSymbol) (parseNames : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs parseNames
        (NativeGoodPairedImage.state m) →
      (∀ mo, DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) (dones mo)) →
      (∀ j, j < H → NativeEditFringes.sequence (decs j)
        (DualPatchFringes.form (xs j)) = NativeGoodTextImage.levelText ops
          (ts.map ParseSymbol.letter) j) →
      ∀ (fw : NativeGoodCanonicalTextImage.FallbackWitness sc M X E N C ts m),
      (∀ x ∈ fw.L, parseNames 0 x = fw.L.idxOf x) →
      NativeGoodEditIngress.GoodLive (RangeTree.RAM.cap sc) fw.U fw.inv fw.B fw.top fw.t fw.L fw.old
        ts (NativeGoodPairedImage.state m) →
      ∀ (i : ℕ) (e : NativeLetterIngress.Edit),
      (e.operation i).Valid ts → (e.radix fw.B)^3 < RangeTree.RAM.cap sc →
      fw.top + NativeLetterIngress.allocated fw.t e + NativeRawBaseReplacement.used e +
        1100 * NativeRunRejectedEdit.spliceScale ts.length e.newLength ^ 2 ≤
          NativeEnterRejectedMode.width fw.U →
      (∀ id < fw.L.length + 1, fw.top + NativeLetterIngress.allocated fw.t e +
        NativeRawBaseReplacement.used e +
        SignatureArena.spliceWords fw.old (NativeRawBaseEditMeaning.replacement e id) i e.oldLength ≤
          NativeEnterRejectedMode.width fw.U) →
      let s' := (NativeGoodPairedImage.state m).put NativeRejectedHardQuery.flagCell 1
      s'.mem 4 = e.tag → s'.mem 45 = i → e.rawInput s' →
      (NativeGoodPairedImage.state m).mem DualPatchFringes.oldMiddle = NativeEnterRejectedMode.middle fw.U →
      (NativeGoodPairedImage.state m).mem DualPatchFringes.newMiddle = NativeEnterRejectedMode.middle fw.U →
      ∃ (cost words : ℕ) (s₀ u d : RangeTree.RAM.NatState) (L' : List ParseSymbol),
        cost ≤ NativeLetterIngress.duration fw.t (fw.old.map SignatureArena.encode) e + 5 ∧
        words ≤ NativeLetterIngress.allocated fw.t e ∧
        BEval (RangeTree.RAM.cap sc)
          (Cmd.seq (NativeGoodEditIngressProgram.program fw.U fw.inv)
            NativeStartEditDirectory.program)
          (NativeGoodPairedImage.state m) (5+cost) d ∧
        NativeStartEditDirectory.Prepared (RangeTree.RAM.cap sc) fw.B fw.top
          (NativeEnterRejectedMode.width fw.U) (NativeEnterRejectedMode.middle fw.U)
          (NativeEnterRejectedMode.middle fw.U) (NativeEnterRejectedMode.descriptor fw.U)
          fw.inv i fw.t fw.L e ts s₀ u d words L' ∧
        WindowResult ops ts fw.L parseNames e i (NativeEnterRejectedMode.middle fw.U)
          (NativeEnterRejectedMode.middle fw.U) u d L'

end DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared


