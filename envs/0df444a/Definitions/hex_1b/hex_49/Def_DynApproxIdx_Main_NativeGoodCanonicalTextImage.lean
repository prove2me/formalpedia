-- Prove2me | Definitions.hex_1b.hex_49.Def_DynApproxIdx_Main_NativeGoodCanonicalTextImage
-- name    : DynApproxIdx_Main_NativeGoodCanonicalTextImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T10:46:06.171512+00:00
-- url     : https://prove2.me/theorems/1b495062-88f9-5f1c-a297-7908a525f2a3
-- title:
--   Initialization of the canonical-name good parse image
-- statement:
--   The fixed-scale initializer creates the paired fallback and parse images at empty text. The canonical level-zero name condition holds vacuously at that point, yielding the stronger good-image predicate used to connect future raw edits to parse repair.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for DynApproxIdx.Main.theorem_1_1, strengthening the empty good-image initialization with a canonical level-zero naming invariant.

import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage

namespace DynApproxIdx.Main.NativeGoodCanonicalTextImage
open FixedScaleController DirectoryParseRepair NativeGoodPairedImage NativeGoodTextImage
open NativeGoodFallbackImage NativeFallbackLedger NativeParseLevelsNoLetter NativeEditFringes
open DualPatchFringes OrderedNameTable NativeNumericFormation

/-- A fallback-image witness with its raw-letter vocabulary kept explicit. -/
structure FallbackWitness {w : ℕ} (sc M X E N C : ℕ) (ts : List ℕ)
    (m : ℕ → BitVec w) where
  U : ℕ
  inv : ℕ
  B : ℕ
  top : ℕ
  t : OrderedNameTable.Table
  L : List ParseSymbol
  old : OrderedNameTable.Table
  live : NativeRejectedLive.Live (RangeTree.RAM.cap sc) U inv B top t L old ts
    (NativeGoodPairedImage.state (Function.update m NativeRejectedHardQuery.flagCell 1))
  count : ((Function.update m NativeRejectedHardQuery.flagCell 1) (header+2)).toNat ≤ N
  nonempty : 0 < L.length
  remainingNames : L.length + (N-((Function.update m NativeRejectedHardQuery.flagCell 1) (header+2)).toNat)+8 ≤ U
  radix : B ≤ sc+1
  textBound : M ≤ U
  room : top + (N-((Function.update m NativeRejectedHardQuery.flagCell 1) (header+2)).toNat)*E ≤ NativeEnterRejectedMode.width U
  cells : NativeCellCountFrame.cellsIn (Function.update m NativeRejectedHardQuery.flagCell 1)
    (NativeFallbackLedger.counted U inv M) ≤ (X+((Function.update m NativeRejectedHardQuery.flagCell 1) (header+2)).toNat*E : ℕ)
  growth : NativeFallbackImage.growth U M ≤ E
  editCost : NativeFallbackImage.editCost U M ≤ C
  queryCost : NativeFallbackImage.queryCost M ≤ C

/-- A good image whose level-zero name map uses the same canonical indices as the fallback
letter vocabulary. This is the cross-image invariant needed to feed prepared raw edits into
the persistent parse repair. -/
def Image (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w) : Prop :=
  NativeGoodPairedImage.Image w sc M X E N C D H U ops arenas es ts coins m ∧
  ∃ (top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (NativeGoodPairedImage.state m) ∧
    (∀ mo, highReady (minSource D H) (dones mo)) ∧
    (∀ j, j < H → NativeEditFringes.sequence (decs j)
      (DualPatchFringes.form (xs j)) = NativeGoodTextImage.levelText ops (ts.map ParseSymbol.letter) j) ∧
    (es = [] ∨
      ∃ fw : FallbackWitness sc M X E N C ts m,
        ∀ x ∈ fw.L, names 0 x = fw.L.idxOf x)

def InitSpec : Prop :=
  ∀ (w sc M X E N C b power k scale R B jobs : ℕ)
    (ops : ℕ → FragmentPass) (z : DynBrooks.Config w),
    let U := FixedScaleController.arenaSize b power scale
    let H := FixedScaleController.levels b scale
    FixedScaleController.Initialized b power k scale
      (FixedScaleController.observe (DynApproxIdx.Main.initConfig w [k, scale]))
      (FixedScaleController.observe z) →
    (∀ i, (FixedScaleController.observe (DynApproxIdx.Main.initConfig w [k, scale])).mem i = 0) →
    (∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) →
    B < R → 128 ≤ U → 66*U+32 ≤ jobs → jobs+U+1 < R → H+1 < R →
    FixedScaleController.firstSource b scale ≤ U → (71+H)*U < R → z.coinPos = 0 →
    Image w sc M X E N C FixedScaleController.directory H U ops
      (NativeParseLevelsInit.arenas R B jobs U H) [] [] 0 z.mem

def StableSpec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) (es : List Op) (ts : List ℕ)
    (coins : ℕ) (a b : DynBrooks.Config w),
    Image w sc M X E N C D H U ops arenas es ts coins a.mem →
    NativeRunEditDirectory.Stable a b →
    Image w sc M X E N C D H U ops arenas es ts coins b.mem

end DynApproxIdx.Main.NativeGoodCanonicalTextImage


