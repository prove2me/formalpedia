-- Prove2me | Definitions.hex_62.hex_3c.Def_DynApproxIdx_Main_NativeFirstRawParse
-- name    : DynApproxIdx_Main_NativeFirstRawParse
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:55:44.411677+00:00
-- url     : https://prove2.me/theorems/623c77c4-1b78-5731-b0bc-3122c6667a02
-- title:
--   The initialized parse and fallback ledger after the first raw insertion
-- statement:
--   For a positive parse height with separated memory regions, the first insertion leaves the indexed header and empty measured parse intact while recording the singleton raw tree in the saved bank. The required geometric inequalities hold in particular for level parameter at most six, power at most one, scale at least two and total size parameter at least scale plus two.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_01.hex_8c.Def_DynApproxIdx_Main_NativeFirstRawRoundTrip
import Definitions.hex_b4.hex_ca.Def_DynApproxIdx_Main_NativeRawSwapParseFrame
import Definitions.hex_4e.hex_12.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterInit

namespace DynApproxIdx.Main.NativeFirstRawParse
open DynBrooks RangeTree.RAM
open FixedScaleController (header directory levels firstSource arenaSize observe headerAt)
open NativeFallbackWindowCapacity (Room initialTop perEdit peak)
open NativeAssembleCoinFixedScale (Handoff)
open NativeGoodHandlerCoreWindow (AfterGate)
open NativeInitialWindow (Ready image)
open NativeFirstRawRoundTrip (code endAt)
open NativeParseLevelsNoLetter (ImageWithNoLetter)
open NativeParseLevelsInit (arenas rows)
open NativeRawHeaderSwap (Swapped)
open NativeFallbackLedger (FallbackAt)

/-- The two measured companion planes end at or before 66 times the
parse arena size. The raw tree starts beyond the job buffer base. -/
structure Geometry (b p s sc : ℕ) : Prop where
  positive : 0 < levels b s
  source : firstSource b s ≤ arenaSize b p s
  separated : 67*arenaSize b p s ≤ initialTop s
  high : (71+levels b s)*arenaSize b p s < cap sc

/-- The pre-gate initialized image follows any valid insertion handoff. -/
def AtEntry : Prop :=
  ∀ (w b p k s a entry upd hard pc : ℕ) (space : ℝ) (v u c : Config w),
    image b p k s [] [] v.coinPos v.mem →
    Handoff entry upd hard k 0 (.ins 0 a) [] space v u → AfterGate u c pc →
    image b p k s [] [] c.coinPos c.mem

/-- Execute the first physical raw insertion and restore the active
empty indexed parse. The next exchange recovers the raw singleton. -/
def Run : Prop :=
  ∀ (w b p k s sc a M N X pc : ℕ) (R : Program) (η : ℕ→BitVec w) (c : Config w)
    (ops : ℕ → FragmentPass) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ),
    let H := levels b s
    let U := arenaSize b p s
    Room s sc M N → 1 ≤ N → a ≤ sc → Geometry b p s sc →
    NativeFirstRawEditLink.Width sc w → firstSource b s+15 ≤ X →
    Ready b s k a c → image b p k s [] [] c.coinPos c.mem →
    (∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) →
    c.pc = pc → At R pc (code pc) →
    ∃ t, let d := run R η c t
      t ≤ 130+NativeFirstRawEditLink.work ∧ d.pc = endAt pc ∧
      d.input = [] ∧ d.output = c.output ∧
      headerAt (observe d).mem b p k s ∧
      ImageWithNoLetter ops (arenas (cap sc) U (67*U) U H)
        directory H (firstSource b s) U (rows U) (fun _ => none)
        (fun _ => ∅) decs names (observe d) ∧
      (∀ j, firstSource b s ≤ j → j < initialTop s → d.mem j = 0) ∧
      (∀ m, Swapped H d.mem m →
        FallbackAt sc M X (perEdit s M) N (peak s M) 1 [a] m ∧
        0 < (m (header+9)).toNat) ∧
      (∀ j<t, ¬IsCompleted R (run R η c j)) ∧
      ∀ j≤t, (run R η c j).coinPos = 0 ∧ usedCells (run R η c j) ≤ usedCells c+j

def Spec : Prop :=
  (∀ b p s sc, b ≤ 6 → p ≤ 1 → 2 ≤ s → s+2 ≤ sc → Geometry b p s sc) ∧
  AtEntry ∧ Run

end DynApproxIdx.Main.NativeFirstRawParse


