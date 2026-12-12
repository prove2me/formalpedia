-- Prove2me | Definitions.hex_64.hex_5f.Def_DynApproxIdx_Main_NativeGoodFallbackImage
-- name    : DynApproxIdx_Main_NativeGoodFallbackImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T02:26:48.440357+00:00
-- url     : https://prove2.me/theorems/645f08b7-f6b6-5352-b79d-25848a38e27f
-- title:
--   Use the stable fallback ledger as the good-mode image
-- statement:
--   The image keeps the good-mode flag clear and requires the raw fallback live-text relation after any nonempty edit history. At the empty initial history it requires only the initialized header flag, allowing the first residual operation to bootstrap the fallback state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger
import Definitions.hex_21.hex_cd.Def_DynApproxIdx_Main_NativeDirectFixedScaleInvariant

namespace DynApproxIdx.Main.NativeGoodFallbackImage
open FixedScaleController (header)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackLedger (FallbackAt)
open NativeDirectFixedScaleInvariant (Image Stable)

/-- The good-mode invariant is the clear sticky flag plus the raw fallback image after at least
one edit. At the empty initial history, the fixed-scale initializer supplies only the flag/header;
the first residual operation may install the raw fallback image. -/
def image {w : ℕ} (sc M X E N C : ℕ) : Image w := fun es ts _ m =>
  (m flagCell).toNat = 0 ∧
  (es = [] → ts = []) ∧
  (es ≠ [] → FallbackAt sc M X E N C es.length ts (Function.update m flagCell 1))

def Spec : Prop :=
  ∀ (sc M X E N C w : ℕ),
    Stable (image (w:=w) sc M X E N C) ∧
    (∀ (b power k s : ℕ) (z : DynBrooks.Config w),
      FixedScaleController.Initialized b power k s
        (FixedScaleController.observe (DynApproxIdx.Main.initConfig w [k,s]))
        (FixedScaleController.observe z) →
      z.coinPos = 0 → image (w:=w) sc M X E N C [] [] 0 z.mem)

end DynApproxIdx.Main.NativeGoodFallbackImage


