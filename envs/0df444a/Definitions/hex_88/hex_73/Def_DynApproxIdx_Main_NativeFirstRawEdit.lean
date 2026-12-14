-- Prove2me | Definitions.hex_88.hex_73.Def_DynApproxIdx_Main_NativeFirstRawEdit
-- name    : DynApproxIdx_Main_NativeFirstRawEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:34:59.722236+00:00
-- url     : https://prove2.me/theorems/88730108-8b4c-508c-b9e1-89b916fbbaa0
-- title:
--   Initializing the raw edit arena from the fixed-scale header
-- statement:
--   A fixed RAM command reads the scale $s$ and installs the empty raw dictionary, allocation cursor, radix and fallback buffers on the first edit. If the root is already positive the command leaves memory unchanged. Under the fallback capacity bounds the command costs thirteen natural evaluation steps for initialization and one on the positive-root path. It preserves all memory outside the configuration fields.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_dd.hex_75.Def_DynApproxIdx_Main_NativeGoodEmptyLiveSeed
import Definitions.hex_fc.hex_9c.Def_DynApproxIdx_Main_NativeFallbackWindowCapacity

namespace DynApproxIdx.Main.NativeFirstRawEdit
open RangeTree.RAM
open FixedScaleController (header directory)
open NativeFallbackWindowCapacity (arena inverse initialTop Room)
open NativeGoodEditIngress (GoodLive)
open NativeRejectedHardQuery (flagCell)

/-- Read the scale established by the fixed-scale initializer. Each layout word
is an affine function of the square of that scale. -/
def scale : Expr := .load (.lit (header+1))
def word (coefficient offset : ℕ) : Expr :=
  Expr.lit coefficient * (scale * scale) + Expr.lit offset

def layout : List (ℕ × ℕ × ℕ) :=
  [(header+7,16384,0), (header+8,250000,0), (header+9,0,0), (header+10,0,3),
    (141,71*16384,0), (142,72*16384,0), (143,73*16384,0), (144,0,0),
    (145,70*16384,0), (146,68*16384,0), (147,69*16384,8), (148,69*16384,16)]

def stores (entries : List (ℕ × ℕ × ℕ)) : Cmd :=
  cmds (entries.map fun (address, coefficient, offset) =>
    .store (.lit address) (word coefficient offset))

def setup : Cmd := stores layout

/-- The append-only raw dictionary stays nonempty after the first insertion,
including after an edit that deletes the last text letter. -/
def program : Cmd :=
  .ifLt (.load (.lit (header+9))) 1 setup .skip

def seed (s : ℕ) (z : NatState) : NatState :=
  NativeGoodEmptyLiveSeed.seed (arena s) (inverse s) 3 (initialTop s)
    (z.put (header+7) (arena s))

def Spec : Prop :=
  (∀ (s sc M N : ℕ) (z : NatState), Room s sc M N →
    z.mem (header+1) = s → s < cap sc →
    z.mem (header+9) = 0 → z.mem directory = 0 →
    z.mem (header+3) = 0 → z.mem flagCell = 0 →
    BEval (cap sc) program z 13 (seed s z) ∧
    GoodLive (cap sc) (arena s) (inverse s) 3 (initialTop s) none [] none [] (seed s z) ∧
    (∀ j, j ∉ layout.map Prod.fst → (seed s z).mem j = z.mem j) ∧
    (seed s z).input = z.input ∧ (seed s z).output = z.output) ∧
  (∀ (R : ℕ) (z : NatState), header+9 < R →
    0 < z.mem (header+9) → z.mem (header+9) < R → BEval R program z 1 z) ∧
  program.room

end DynApproxIdx.Main.NativeFirstRawEdit


