-- Prove2me | Definitions.hex_0d.hex_04.Def_DynApproxIdx_Main_NativeBoundedFallbackLongRouteCode
-- name    : DynApproxIdx_Main_NativeBoundedFallbackLongRouteCode
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T19:34:02.176975+00:00
-- url     : https://prove2.me/theorems/0d04942e-4571-57c3-b543-0b6a88d3340d
-- title:
--   Emitted code location of the bounded fallback long branch
-- statement:
--   The emitted bounded fallback query-input program contains the streaming long-route program at the calculated offset after the cutoff test, short-route code, and branch jump.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; physical fallback query dispatch.

import Definitions.hex_5a.hex_9f.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAM

namespace DynApproxIdx.Main.NativeBoundedFallbackLongRouteCode
open RangeTree.RAM
open DynBrooks
open RangeTree.RAM.Expr (reg)
open NativeBoundedFallbackQueryInput

def longOffset (frame : ℕ) := NativeQueryPatternCutoff.program.emit.size+
  (testCode (reg 7) (reg 0)).size+(shortRoute frame).emit.size+2
def longPc (frame pc : ℕ) := pc+longOffset frame

def Spec : Prop :=
  ∀ (frame pc : ℕ),
    At ((NativeBoundedFallbackQueryInput.program frame).emit.code pc)
      (longOffset frame) (longRoute.emit.code (longPc frame pc))
end DynApproxIdx.Main.NativeBoundedFallbackLongRouteCode


