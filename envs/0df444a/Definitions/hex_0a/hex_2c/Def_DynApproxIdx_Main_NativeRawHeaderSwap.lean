-- Prove2me | Definitions.hex_0a.hex_2c.Def_DynApproxIdx_Main_NativeRawHeaderSwap
-- name    : DynApproxIdx_Main_NativeRawHeaderSwap
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:41:24.208349+00:00
-- url     : https://prove2.me/theorems/0a2cabee-ac21-5ebf-86f1-0e6d979dc7ec
-- title:
--   Reversible exchange of the raw and indexed word-RAM headers
-- statement:
--   A fixed block of 65 RAM instructions exchanges fifteen live fields with the first fifteen words after the parse directory. For positive directory height and a representable endpoint, the block preserves the decoded operands, input, output, coin cursor and all unrelated memory except registers 61 through 63. It does not complete an operation, and its space increase is bounded by the elapsed steps at every prefix. Exchanging twice restores every word outside the scratch registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_88.hex_b5.Def_DynApproxIdx_Main_NativeWordBlockExecution
import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout

namespace DynApproxIdx.Main.NativeRawHeaderSwap
open DynBrooks RangeTree.RAM FixedScaleController

/-- Raw length, arena size, cursor, dictionary, radix, sticky flag, the
eight fallback configuration words and the raw root. The program leaves
the directory pointer and height untouched in both modes. -/
def fields : List ℕ := [131,135,136,137,138,140,141,142,143,144,145,146,147,148,160]

def base (H : ℕ) := directory + 5*H
def setup : Block :=
  .seq (.prim (.add 61 133 133)) (.seq (.prim (.add 61 61 61))
    (.seq (.prim (.add 61 61 133)) (.seq (.prim (.add 61 61 132)) (.prim (.one 63)))))

def exchange (r : ℕ) : Block :=
  .seq (.prim (.load 62 61)) (.seq (.prim (.store 61 r))
    (.seq (.prim (.copy r 62)) (.prim (.add 61 61 63))))

def walk : List ℕ → Block
  | [] => .skip
  | r::rs => .seq (exchange r) (walk rs)

def program := Block.seq setup (walk fields)

/-- All fifteen pairs of full words are exchanged, including unrestricted
bit patterns. No scratch word lies in the decoded operation registers. -/
structure Swapped {w : ℕ} (h : ℕ) (a b : ℕ → BitVec w) : Prop where
  active : ∀ i (hi : i < fields.length), b fields[i] = a (base h+i)
  saved : ∀ i (hi : i < fields.length), b (base h+i) = a fields[i]
  frame : ∀ j, j ∉ fields → (j < base h ∨ base h+fields.length ≤ j) →
    (j < 61 ∨ 63 < j) → b j = a j

def Spec : Prop :=
  program.size = 65 ∧
  (∀ (w h pc : ℕ) (P : Program) (η : ℕ → BitVec w) (c : Config w),
    0 < h → base h+fields.length < 2^w →
    (c.mem (header+4)).toNat = directory → (c.mem (header+5)).toNat = h →
    c.pc = pc → At P pc (program.code pc) →
    let d := run P η c 65
    d.pc = pc+65 ∧ d.input = c.input ∧ d.output = c.output ∧ Swapped h c.mem d.mem ∧
    (∀ i < 65, ¬IsCompleted P (run P η c i)) ∧
    ∀ i ≤ 65, (run P η c i).coinPos = c.coinPos ∧ usedCells (run P η c i) ≤ usedCells c+i) ∧
  (∀ (w h : ℕ) (a b c : ℕ → BitVec w), Swapped h a b → Swapped h b c →
    ∀ j, j < 61 ∨ 63 < j → c j = a j)

end DynApproxIdx.Main.NativeRawHeaderSwap


