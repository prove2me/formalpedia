-- Prove2me | Definitions.hex_20.hex_19.Def_DynApproxIdx_Main_NativeEditLayerOriginFit
-- name    : DynApproxIdx_Main_NativeEditLayerOriginFit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T18:37:42.539154+00:00
-- url     : https://prove2.me/theorems/201938b0-f35f-5b85-b6ea-9b3dce51ac2b
-- title:
--   Parent-buffer origins stay within the edit cut
-- statement:
--   Run compression and half compression never increase sequence length. Therefore the temporary origin used to prepare parent patch buffers at a cut is no larger than the cut, and remains in any arena that contains the cut.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; run and half compression passes used by the local patch-buffer preparation program.

import Definitions.hex_29.hex_c7.Def_DynApproxIdx_Main_NativeEditFringes

namespace DynApproxIdx.Main.NativeEditLayerOriginFit
open NativeEditFringes

/-- The temporary origin for preparing the parent buffers stays before the edit cut. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (xs : List ParseSymbol) (cut R : ℕ),
    cut < R → NativeEditFringes.origin op (xs.take cut) < R
end DynApproxIdx.Main.NativeEditLayerOriginFit


