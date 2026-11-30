-- Prove2me | Definitions.hex_a4.hex_f3.Def_PricingWithTips3DM_9c653ddecf6064243cf0ae98
-- name    : PricingWithTips3DM_9c653ddecf6064243cf0ae98
-- status  : Definition
-- author  : @qmaai2907271020
-- created : 2026-10-22T20:51:38.892469+00:00
-- url     : https://prove2.me/theorems/a4f35f91-f738-495a-848b-7d90eda82797
-- title:
--   PricingWithTips 3DM dependency: CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.TransitionScript
-- statement:
--   A private, kernel-checked dependency module used by the formal NP-hardness proof for three-dimensional matching and Theorems 4.1 and 4.2 of arXiv:2507.10872.
-- source:
--   https://github.com/tanktechnology/CLRS-Lean

import Definitions.hex_79.hex_c5.Def_PricingWithTips3DM_89dab67344e90e763b80d488
import Definitions.hex_fa.hex_e5.Def_PricingWithTips3DM_0c9469167e0ca0769953afe0
import Definitions.hex_45.hex_6e.Def_PricingWithTips3DM_77e3fd4e43d1cceb7a224078
import Definitions.hex_a3.hex_28.Def_PricingWithTips3DM_665801546a9504756cd89583
import Definitions.hex_00.hex_e4.Def_PricingWithTips3DM_065b336d64d7948d56c08f3c
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false

/-!
# Runtime script for one local Cook--Levin transition check

This module freezes the exact five semantic phases as operand-bearing runtime
data.  It proves byte-for-byte agreement with `transitionCircuitGateTrace`
before the outer finite controller is introduced.
-/

noncomputable section

namespace CLRS.Chapter34.Turing.PolyBuilder

open CookLevin

/-- Runtime data for the five phases of one local transition check. -/
structure AffineTransitionScript where
  dispatch : List AffineStmtPhase
  narrowFrames : List AffineOrFinPairFrame
  narrowSource : Nat
  eqFrames : List AffineEqFinPairFrame
  finalAnd : AffineAndFinPairFrame

/-- Pure-unary suffix consumed after the statement/dispatch subcontroller.
The two `tick` markers are phase boundaries: narrowing-to-equality and
equality-to-final-conjunction. -/
def encodeAffineTransitionTail (script : AffineTransitionScript) :
    List UnaryFrameSym :=
  encodeAffineOrThenNotInput script.narrowFrames script.narrowSource ++
    [.tick] ++ encodeAffineEqFinFrames script.eqFrames ++
    [.tick] ++ encodeAffineAndFinFrames [script.finalAnd]

/-- Complete runtime input, including the reserved clean exit from the
statement/dispatch subcontroller. -/
def encodeAffineTransitionScript (script : AffineTransitionScript) :
    List AffineStmtScriptSym :=
  encodeAffineStmtTransitionInput script.dispatch
    (encodeAffineTransitionTail script)

/-- Exact forward gate bytes represented by the five runtime phases. -/
def affineTransitionGateStream (script : AffineTransitionScript) :
    List CircuitSym :=
  boolPoolGateStream ++
    affineStmtScriptGateStream script.dispatch ++
    affineOrThenNotGateStream script.narrowFrames script.narrowSource ++
    affineEqFinGateStream script.eqFrames ++
    affineAndFinGateStream [script.finalAnd]

/-- Canonical operand script extracted structurally from one semantic local
transition builder. -/
def compileTransitionScript (tm : _root_.Turing.FinTM2) (H : Nat)
    (base : CircuitBuilder) (current next : CfgWires tm H)
    (hcurrent : current.ValidIn base) (hnext : next.ValidIn base) :
    AffineTransitionScript :=
  let widened := widenCfg base current hcurrent
  let dispatched := dispatchLabels tm H widened.builder widened.constants
    widened.wires widened.valid
  let narrowed := narrowCfg dispatched.builder dispatched.wires dispatched.valid
  let prefixExtension := widened.extension.trans
    (dispatched.extension.trans narrowed.extension)
  let hnextNarrowed : next.ValidIn narrowed.builder :=
    hnext.mono prefixExtension
  let equal := cfgEq narrowed.builder narrowed.wires next narrowed.valid
    hnextNarrowed
  let disjunction := CircuitBuilder.disjunctionGateTrace
    dispatched.builder.gates.length (narrowCfgOverflowWires dispatched.wires)
  { dispatch := compileDispatchScript tm H widened.builder widened.constants
      widened.wires widened.valid
    narrowFrames := affineNarrowCfgFrames dispatched.builder.gates.length
      dispatched.wires
    narrowSource := disjunction.wire
    eqFrames := affineEqFinCanonicalFrames narrowed.builder.gates.length _
      (fun i => narrowed.wires ((cfgSlotEquivFin tm H).symm i))
      (fun i => next ((cfgSlotEquivFin tm H).symm i))
    finalAnd :=
      { right := equal.wire
        left := narrowed.fit } }

/-- Interpreting the canonical operand script yields exactly the five-phase
semantic local-transition trace, byte for byte. -/
theorem compileTransitionScript_gateStream_eq_trace
    (tm : _root_.Turing.FinTM2) (H : Nat)
    (base : CircuitBuilder) (current next : CfgWires tm H)
    (hcurrent : current.ValidIn base) (hnext : next.ValidIn base) :
    affineTransitionGateStream
        (compileTransitionScript tm H base current next hcurrent hnext) =
      (transitionCircuitGateTrace tm H base current next hcurrent hnext).gates.flatMap
        encodeCircuitGate := by
  simp only [compileTransitionScript, affineTransitionGateStream,
    transitionCircuitGateTrace]
  rw [compileDispatchScript_gateStream_eq_trace]
  rw [affineNarrowCfgGateStream_eq_trace]
  rw [affineEqFinCanonicalGateStream_eq_trace]
  simp [boolPoolGateStream, affineAndFinGateStream, affineAndGateStream,
    List.flatMap_append, encodeCircuitGate, List.append_assoc]

end CLRS.Chapter34.Turing.PolyBuilder


