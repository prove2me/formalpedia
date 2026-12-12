-- Prove2me | Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage
-- name    : DynApproxIdx_Main_NativeGoodTextImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T07:52:02.781369+00:00
-- url     : https://prove2.me/theorems/6a8b08aa-f759-501a-8e64-b5bf4b12dc51
-- title:
--   Persistent good-mode image with a parse-to-text relation
-- statement:
--   A good-mode image is a raw fallback image paired with a sound parse hierarchy, high-water marks, and a semantic invariant: level $j$ decodes to the result of applying the first $j$ scheduled run/half-compression passes to the current text. The relation is carried together with the existing structural image so an edit proof can state both physical readiness and what every stored level represents.
-- source:
--   Fixed-scale index construction and its run/half-compression parse hierarchy.

import Definitions.hex_0c.hex_25.Def_DynApproxIdx_Main_NativeGoodPairedImage
import Definitions.hex_cb.hex_b4.Def_DynApproxIdx_Main_NativeParseLevelsTextInit
import Definitions.hex_29.hex_c7.Def_DynApproxIdx_Main_NativeEditFringes
import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes
import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit
import Definitions.hex_f7.hex_a1.Def_DynApproxIdx_Main_NativeRunEditDirectory

namespace DynApproxIdx.Main.NativeGoodTextImage
open FixedScaleController DirectoryParseRepair NativeGoodPairedImage NativeParseLevelsNoLetter
open NativeParseLevelsTextInit NativeEditFringes DualPatchFringes OrderedNameTable NativeNumericFormation

/-- Text represented by the parse hierarchy after the first `j` scheduled passes. -/
def levelText (ops : ℕ → FragmentPass) (source : List ParseSymbol) : ℕ → List ParseSymbol
  | 0 => source
  | j+1 => (ops j).apply (levelText ops source j)

/-- A paired good-mode state whose stored parse levels really decode the current raw text. -/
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
      (DualPatchFringes.form (xs j)) = levelText ops (ts.map ParseSymbol.letter) j)

def InitSpec : Prop :=
  ∀ (w sc M X E N C b power k scale R B jobs : ℕ)
    (ops : ℕ → FragmentPass) (z : DynBrooks.Config w),
    let U := FixedScaleController.arenaSize b power scale
    let H := FixedScaleController.levels b scale
    Initialized b power k scale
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

end DynApproxIdx.Main.NativeGoodTextImage


