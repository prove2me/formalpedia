-- Prove2me | Definitions.hex_54.hex_24.Def_DynApproxIdx_Main_NativeRunOverhangWindow
-- name    : DynApproxIdx_Main_NativeRunOverhangWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:54:59.618169+00:00
-- url     : https://prove2.me/theorems/5424f5da-2c0d-5adf-bd7c-4c5b3728c588
-- title:
--   Run the full-text short-window matcher and emit the exact long-pattern answer
-- statement:
--   The native code scans one bounded window for a pattern longer than the current text and streams the correct one-occurrence or reporting answer from its actual output buffer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_2e.hex_dd.Def_DynApproxIdx_Main_NativeOverhangWindow

namespace DynApproxIdx.Main.NativeRunOverhangWindow
open RangeTree.RAM
open NativeApproximatePath (Anchor paths)
open NativeLiteralSliceEqual (Directory Round)
open NativeApproximateWindow (Args within)

def program (κ : QKind) := Cmd.seq NativeApproximateWindow.program (NativeEmitQueryBuffer.program (reportingKind κ))
def work (m k : ℕ) (rows : List Round) (κ : QKind) := NativeApproximateWindow.work m k rows κ+3*k+4

structure Input (R q da db ta tb k : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (P T : List ℕ) (rows : List Round) (κ : QKind) (s : NatState) : Prop where
  buffer : 128 ≤ q ∧ q+40+(4*k+1)<R
  bounds : da<R ∧ db<R ∧ rows.length<R ∧ paths (ShortWindow.canEdit κ) k<R
  shape : k<P.length ∧ T.length<P.length ∧ T.length<R
  parse : Directory R q ta tb name inv s.mem da db (P.map ParseSymbol.letter) (T.map ParseSymbol.letter) rows
  anchor : Anchor s da db q ta tb rows.length (ShortWindow.canEdit κ)
  args : Args s k P.length 0 T.length

def Spec : Prop :=
  (∀ (R q da db ta tb k : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (P T : List ℕ) (rows : List Round) (κ : QKind) (s : NatState),Input R q da db ta tb k name inv P T rows κ s →
      ∃ (cost : ℕ) (d : NatState) (out : List ℕ),cost≤work P.length k rows κ ∧ BEval R (program κ) s cost d ∧
        AnswerOK k P T out κ ∧ d.input=s.input ∧ d.output=s.output++out ∧
        ∀j,128 ≤ j → within q k j → d.mem j=s.mem j) ∧ ∀κ,(program κ).room
end DynApproxIdx.Main.NativeRunOverhangWindow


