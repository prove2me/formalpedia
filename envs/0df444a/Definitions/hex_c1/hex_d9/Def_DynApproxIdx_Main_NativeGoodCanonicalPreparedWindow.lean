-- Prove2me | Definitions.hex_c1.hex_d9.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedWindow
-- name    : DynApproxIdx_Main_NativeGoodCanonicalPreparedWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T11:48:21.293364+00:00
-- url     : https://prove2.me/theorems/c1d90910-fd34-54c3-8412-a975a02dc7ae
-- title:
--   Canonical name agreement for prepared level-zero edit windows
-- statement:
--   Consider a sound stored parse hierarchy whose level-zero name map agrees with the canonical indices of the live fallback vocabulary. If a prepared ingress edit uses that same vocabulary, then the old and new semantic level-zero windows have a common unchanged prefix and suffix, and one name map both preserves all old identifiers and interprets the concrete prepared buffers as source arrays over the extended vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for DynApproxIdx.Main.theorem_1_1, tying the maintained parse and fallback images to the first physical edit window.

import Definitions.hex_0c.hex_25.Def_DynApproxIdx_Main_NativeGoodPairedImage
import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage
import Definitions.hex_1b.hex_49.Def_DynApproxIdx_Main_NativeGoodCanonicalTextImage
import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory

namespace DynApproxIdx.Main.NativeGoodCanonicalPreparedWindow
open NativeGoodTextImage NativeGoodPairedImage NativeParseLevelsNoLetter
open NativeGoodCanonicalTextImage NativeLetterIngress NativeStartEditDirectory NativeNumericFormation NativePatchRelay
open FixedScaleController (PassRow)

/-- Combine the maintained canonical-name invariant with a prepared ingress edit. At level zero,
the semantic edit windows and their concrete RAM buffers then share one stable name map. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : NativeNumericFormation.Pass → NativeMeasuredSplice.Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodPairedImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
      (L : List ParseSymbol) (e : NativeLetterIngress.Edit)
      (s u d : RangeTree.RAM.NatState) (words : ℕ) (L' : List ParseSymbol)
      (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
      (dones : NativeNumericFormation.Pass → Finset ℕ)
      (decs : ℕ → ℕ → ParseSymbol) (parseNames : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs parseNames
        (NativeGoodPairedImage.state m) →
      (∀ mo, DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) (dones mo)) →
      (∀ j, j < H → NativeEditFringes.sequence (decs j)
        (DualPatchFringes.form (xs j)) = NativeGoodTextImage.levelText ops
          (ts.map ParseSymbol.letter) j) →
      NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L' →
      (∃ fw : NativeGoodCanonicalTextImage.FallbackWitness sc M X E N C ts m,
        L = fw.L ∧ ∀ x ∈ fw.L, parseNames 0 x = fw.L.idxOf x) →
      (∃ pre suf : List ParseSymbol,
        NativeGoodTextImage.levelText ops (ts.map ParseSymbol.letter) 0 =
          pre ++ List.replicate e.oldLength (ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)) ++ suf ∧
        NativeGoodTextImage.levelText ops (((e.operation i).apply ts).map ParseSymbol.letter) 0 =
          pre ++ List.replicate e.newLength (ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)) ++ suf) ∧
      ∃ (name' : ParseSymbol → ℕ),
        (∀ x ∈ L, name' x = parseNames 0 x) ∧
        (∀ x ∈ L', name' x = L'.idxOf x) ∧
        (let char := ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)
         name' char = u.mem 56 ∧
         wordsAt d.mem bo (source (spelling L') (fun _ => false)
           (List.map name' (List.replicate e.oldLength char))) ∧
         wordsAt d.mem bn (source (spelling L') (fun _ => false)
           (List.map name' (List.replicate e.newLength char))) )

end DynApproxIdx.Main.NativeGoodCanonicalPreparedWindow


