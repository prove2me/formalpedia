-- Prove2me | Definitions.hex_7f.hex_13.Def_DynApproxIdx_Main_NativeGoodPairedTextImageInit
-- name    : DynApproxIdx_Main_NativeGoodPairedTextImageInit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T07:13:33.840061+00:00
-- url     : https://prove2.me/theorems/7f13f8f9-d80f-5cfa-9659-b2573530f9cf
-- title:
--   Semantically faithful empty initialization of the paired good-mode image
-- statement:
--   At initialization, the fallback text and every stored parse level represent the empty string. If $T_0=\varnothing$ and $T_{j+1}=\operatorname{pass}_j(T_j)$ for the scheduled run or half-compression pass, the initialized level-$j$ tree decodes to $T_j$. This strengthens the structural paired-image initialization with the parse-to-text relation needed to start a faithful update invariant.
-- source:
--   Derived from the fixed-scale initialization and the run/half parse hierarchy definitions.

import Definitions.hex_2d.hex_0d.Def_DynApproxIdx_Main_NativeGoodPairedImageInit
import Definitions.hex_cb.hex_b4.Def_DynApproxIdx_Main_NativeParseLevelsTextInit

namespace DynApproxIdx.Main.NativeGoodPairedTextImageInit
open DynBrooks FixedScaleController DirectoryParseRepair NativeNumericFormation
open NativeGoodPairedImage NativeParseLevelsInit NativeParseLevelsNoLetter NativeParseLevelsTextInit

def Spec : Prop :=
  ∀ (w sc M X E N C b power k scale R B jobs : ℕ)
    (ops : ℕ → FragmentPass) (z : Config w),
    let U := arenaSize b power scale
    let H := levels b scale
    Initialized b power k scale
      (FixedScaleController.observe (initConfig w [k, scale])) (FixedScaleController.observe z) →
    (∀ i, (FixedScaleController.observe (initConfig w [k, scale])).mem i = 0) →
    (∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) →
    B < R → 128 ≤ U → 66*U+32 ≤ jobs → jobs+U+1 < R → H+1 < R →
    FixedScaleController.firstSource b scale ≤ U → (71+H)*U < R → z.coinPos = 0 →
    NativeGoodPairedImage.Image w sc M X E N C FixedScaleController.directory H U ops
      (arenas R B jobs U H) [] [] 0 z.mem ∧
    ∃ (rows : ℕ → PassRow) (dones : Pass → Finset ℕ)
      (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ),
      rows = NativeParseLevelsInit.rows U ∧
      dones = (fun _ : Pass => (∅ : Finset ℕ)) ∧
      decs = (fun (_ : ℕ) (_ : ℕ) => ParseSymbol.letter 0) ∧
      ImageWithNoLetter ops (arenas R B jobs U H) FixedScaleController.directory H
        (FixedScaleController.firstSource b scale) U rows (fun _ => none) dones decs names
        (NativeGoodPairedImage.state z.mem) ∧
      (∀ mo, highReady (minSource FixedScaleController.directory H) (dones mo)) ∧
      (∀ j, j < H → NativeEditFringes.sequence (decs j)
        (DualPatchFringes.form ((fun _ => none : ℕ → OrderedNameTable.Table) j)) = emptyTextAt ops j)

end DynApproxIdx.Main.NativeGoodPairedTextImageInit


