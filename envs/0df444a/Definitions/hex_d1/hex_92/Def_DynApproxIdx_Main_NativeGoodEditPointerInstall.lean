-- Prove2me | Definitions.hex_d1.hex_92.Def_DynApproxIdx_Main_NativeGoodEditPointerInstall
-- name    : DynApproxIdx_Main_NativeGoodEditPointerInstall
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T01:57:43.005616+00:00
-- url     : https://prove2.me/theorems/d192b021-a222-57d1-8946-8af28f255195
-- title:
--   Install the good edit middle-window pointers
-- statement:
--   The constructor stores the shared middle-buffer address in the old and new window pointer cells, proves that the two RAM stores preserve the fallback-shaped live parse and dictionary image, and returns a ready GoodLive state for the accepted edit ingress adapter.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d9.hex_cb.Def_DynApproxIdx_Main_NativeGoodEditIngress
import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main.NativeGoodEditPointerInstall
open RangeTree.RAM NativeGoodEditIngress NativeRejectedLive
open NativeEnterRejectedMode DualPatchFringes

/-- Initialize the two middle-window control cells to the common middle buffer. -/
def program (U : ℕ) : Cmd :=
  Cmd.seq (.store (.lit oldMiddle) (.lit (middle U)))
    (.store (.lit newMiddle) (.lit (middle U)))

/-- The two cells are outside the live raw image's fixed configuration and above-160 heaps, so
they can be installed before the ordinary good-edit ingress prefix without invalidating it. -/
def Spec : Prop :=
  ∀ (R U inv B top : ℕ) (t : OrderedNameTable.Table) (L : List ParseSymbol)
    (old : OrderedNameTable.Table) (T : List ℕ) (s : NatState),
    GoodLive R U inv B top t L old T s →
    ∃ d, BEval R (program U) s 2 d ∧ GoodLive R U inv B top t L old T d ∧
      d.mem oldMiddle = middle U ∧ d.mem newMiddle = middle U

end DynApproxIdx.Main.NativeGoodEditPointerInstall


