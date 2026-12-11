-- Prove2me | Definitions.hex_c5.hex_39.Def_DynApproxIdx_Main_NativeRefreshInverseRegister
-- name    : DynApproxIdx_Main_NativeRefreshInverseRegister
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:22:41.411496+00:00
-- url     : https://prove2.me/theorems/c539cbda-a366-52d0-aa9c-8e925f748b87
-- title:
--   Restore the permanent inverse-vocabulary pointer
-- statement:
--   The native arithmetic computes the permanent inverse plane from the installed scale and directory depth.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_30.hex_09.Def_DynApproxIdx_Main_NativeSealPermanentEdit

namespace DynApproxIdx.Main.NativeRefreshInverseRegister
open RangeTree.RAM
open FixedScaleController (header)
open NativePermanentEditLayout (inverse)
open NativeSealPermanentEdit (restoreInverse)

def Spec : Prop :=
  (∀ (R U H : ℕ) (s : NatState),160 < R → 256 ≤ U → inverse U H<R →
    s.mem (header+5)=H → s.mem (header+7)=U →
    BEval R restoreInverse s 1 (s.put 48 (inverse U H))) ∧ restoreInverse.room
end DynApproxIdx.Main.NativeRefreshInverseRegister


