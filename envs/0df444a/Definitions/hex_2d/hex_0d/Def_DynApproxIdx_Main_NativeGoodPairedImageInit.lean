-- Prove2me | Definitions.hex_2d.hex_0d.Def_DynApproxIdx_Main_NativeGoodPairedImageInit
-- name    : DynApproxIdx_Main_NativeGoodPairedImageInit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T06:25:19.108428+00:00
-- url     : https://prove2.me/theorems/2d0dbb4f-5156-5c83-886f-82c55a6d17a7
-- title:
--   Initialization of the paired fallback and parse image
-- statement:
--   For the empty text, the good-mode memory can carry both the exact fallback state and the standard empty parse hierarchy. This packages their initialization under the capacity and alternating-pass conditions of the fixed-scale parser.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; initialization of the fallback and parse structures.

import Definitions.hex_0c.hex_25.Def_DynApproxIdx_Main_NativeGoodPairedImage
import Definitions.hex_4e.hex_12.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterInit

namespace DynApproxIdx.Main.NativeGoodPairedImageInit
open DynBrooks FixedScaleController DirectoryParseRepair NativeNumericFormation
open NativeGoodPairedImage NativeParseLevelsInit
open NativeParseLevelsNoLetterInit

/-- At the empty text, the fallback memory and the standard empty parse hierarchy form the
structural paired good-mode image. -/
def Spec : Prop :=
  ∀ (w sc M X E N C b power k scale R B jobs : ℕ)
    (ops : ℕ → FragmentPass) (z : Config w),
    let U := arenaSize b power scale
    let H := levels b scale
    FixedScaleController.Initialized b power k scale
      (FixedScaleController.observe (initConfig w [k, scale])) (FixedScaleController.observe z) →
    (∀ i, (FixedScaleController.observe (initConfig w [k, scale])).mem i = 0) →
    (∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) →
    B < R → 128 ≤ U → 66*U+32 ≤ jobs → jobs+U+1 < R → H+1 < R →
    FixedScaleController.firstSource b scale ≤ U → (71+H)*U < R →
    z.coinPos = 0 →
    NativeGoodPairedImage.Image w sc M X E N C FixedScaleController.directory H U ops
      (arenas R B jobs U H) [] [] 0 z.mem

end DynApproxIdx.Main.NativeGoodPairedImageInit


