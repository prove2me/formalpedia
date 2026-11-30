-- Prove2me | Definitions.hex_58.hex_f0.Def_PricingWithTips3DM_449d381c7c7855a2db96dbf7
-- name    : PricingWithTips3DM_449d381c7c7855a2db96dbf7
-- status  : Definition
-- author  : @qmaai2907271020
-- created : 2026-10-23T00:05:50.532287+00:00
-- url     : https://prove2.me/theorems/58f0997e-61cc-40e5-9e7f-22b60eec94c7
-- title:
--   PricingWithTips 3DM dependency: CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.CookLevin.Circuitization.GeneratorTransitionStatementStackRouteDescriptorExecution
-- statement:
--   A private, kernel-checked dependency module used by the formal NP-hardness proof for three-dimensional matching and Theorems 4.1 and 4.2 of arXiv:2507.10872.
-- source:
--   https://github.com/tanktechnology/CLRS-Lean

import Definitions.hex_c3.hex_e3.Def_PricingWithTips3DM_8996568dc69cf238a811b660
import Definitions.hex_19.hex_83.Def_PricingWithTips3DM_2e31a0ee5c9888f7211c0961
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false

/-!
# Executing selected stack-route progression descriptors

The raw verifier input now supplies exactly the marked descriptors belonging
to one selected stack.  This file removes their descriptor-local markers,
repackages the result as the canonical progression-family encoding, and runs
the existing fixed polynomial-time progression controller.
-/

noncomputable section

namespace CLRS.Chapter34.Turing.CookLevin

open PolyBuilder

/-- All selected height progressions in transition-row order. -/
noncomputable def verifierTransitionStackRouteHeightProgressions
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) (input : List Γ) :
    List AffineUnaryTripleProgression :=
  (verifierTransitionRowSeeds W input).flatMap fun seed =>
    transitionStackRouteHeightProgressions W.machine.tm seed k

/-- All selected cell progressions in transition-row order. -/
noncomputable def verifierTransitionStackRouteCellProgressions
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) (input : List Γ) :
    List AffineUnaryTripleProgression :=
  (verifierTransitionRowSeeds W input).flatMap fun seed =>
    transitionStackRouteCellProgressions W.machine.tm seed k

/-- Canonical adjacent descriptor stream for the selected height family. -/
noncomputable def verifierTransitionStackRouteHeightDescriptorFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) (input : List Γ) : List UnaryFrameSym :=
  unmarkAffineUnaryTripleProgressionRows
    (verifierTransitionStackRouteHeightMarkedDescriptorFrames W k input)

/-- Canonical adjacent descriptor stream for the selected cell family. -/
noncomputable def verifierTransitionStackRouteCellDescriptorFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) (input : List Γ) : List UnaryFrameSym :=
  unmarkAffineUnaryTripleProgressionRows
    (verifierTransitionStackRouteCellMarkedDescriptorFrames W k input)

/-- Marker removal recovers exactly the selected height progression encoding. -/
theorem verifierTransitionStackRouteHeightDescriptorFrames_eq
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) (input : List Γ) :
    verifierTransitionStackRouteHeightDescriptorFrames W k input =
      encodeAffineUnaryTripleProgressionFamily
        (verifierTransitionStackRouteHeightProgressions W k input) := by
  unfold verifierTransitionStackRouteHeightDescriptorFrames
    verifierTransitionStackRouteHeightProgressions
  rw [verifierTransitionStackRouteHeightMarkedDescriptorFrames_eq_routeProgressions]
  rw [encodeAffineUnaryTripleProgressionMarkedFamily_flatMap]
  exact unmarkAffineUnaryTripleProgressionRows_encode _

/-- Marker removal recovers exactly the selected cell progression encoding. -/
theorem verifierTransitionStackRouteCellDescriptorFrames_eq
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) (input : List Γ) :
    verifierTransitionStackRouteCellDescriptorFrames W k input =
      encodeAffineUnaryTripleProgressionFamily
        (verifierTransitionStackRouteCellProgressions W k input) := by
  unfold verifierTransitionStackRouteCellDescriptorFrames
    verifierTransitionStackRouteCellProgressions
  rw [verifierTransitionStackRouteCellMarkedDescriptorFrames_eq_routeProgressions]
  rw [encodeAffineUnaryTripleProgressionMarkedFamily_flatMap]
  exact unmarkAffineUnaryTripleProgressionRows_encode _

/-- One fixed polynomial-time TM2 emits the canonical selected height
descriptor family directly from the original verifier word. -/
noncomputable def
    verifierTransitionStackRouteHeightDescriptorFrames_computableInPolyTime
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) :
    _root_.Turing.TM2ComputableInPolyTime id id
      (verifierTransitionStackRouteHeightDescriptorFrames W k) := by
  let composed :=
    _root_.Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch
      (verifierTransitionStackRouteHeightMarkedDescriptorFrames_computableInPolyTime
        W k)
      unmarkAffineUnaryTripleProgressionRows_computableInPolyTime
  let result := Classical.choice composed
  exact
    { tm := result.tm
      inputAlphabet := result.inputAlphabet
      outputAlphabet := result.outputAlphabet
      time := result.time
      outputsFun := fun input => by
        have run := result.outputsFun input
        simpa only [Function.comp_apply, id_eq,
          verifierTransitionStackRouteHeightDescriptorFrames] using run }

/-- One fixed polynomial-time TM2 emits the canonical selected cell
descriptor family directly from the original verifier word. -/
noncomputable def
    verifierTransitionStackRouteCellDescriptorFrames_computableInPolyTime
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) :
    _root_.Turing.TM2ComputableInPolyTime id id
      (verifierTransitionStackRouteCellDescriptorFrames W k) := by
  let composed :=
    _root_.Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch
      (verifierTransitionStackRouteCellMarkedDescriptorFrames_computableInPolyTime
        W k)
      unmarkAffineUnaryTripleProgressionRows_computableInPolyTime
  let result := Classical.choice composed
  exact
    { tm := result.tm
      inputAlphabet := result.inputAlphabet
      outputAlphabet := result.outputAlphabet
      time := result.time
      outputsFun := fun input => by
        have run := result.outputsFun input
        simpa only [Function.comp_apply, id_eq,
          verifierTransitionStackRouteCellDescriptorFrames] using run }

/-- Executed triple-row stream of the selected height progressions. -/
noncomputable def verifierTransitionStackRouteHeightProgressionFrameStream
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) (input : List Γ) : List UnaryFrameSym :=
  affineUnaryTripleProgressionFamilyFrameStream
    (verifierTransitionStackRouteHeightProgressions W k input)

/-- Executed triple-row stream of the selected cell progressions. -/
noncomputable def verifierTransitionStackRouteCellProgressionFrameStream
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) (input : List Γ) : List UnaryFrameSym :=
  affineUnaryTripleProgressionFamilyFrameStream
    (verifierTransitionStackRouteCellProgressions W k input)

/-- A fixed polynomial-time TM2 executes all selected height progressions
directly from the raw verifier input. -/
noncomputable def
    verifierTransitionStackRouteHeightProgressionFrameStream_computableInPolyTime
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) :
    _root_.Turing.TM2ComputableInPolyTime id id
      (verifierTransitionStackRouteHeightProgressionFrameStream W k) := by
  let descriptors :=
    verifierTransitionStackRouteHeightDescriptorFrames_computableInPolyTime W k
  let structured : _root_.Turing.TM2ComputableInPolyTime id
      encodeAffineUnaryTripleProgressionFamily
      (verifierTransitionStackRouteHeightProgressions W k) :=
    { tm := descriptors.tm
      inputAlphabet := descriptors.inputAlphabet
      outputAlphabet := descriptors.outputAlphabet
      time := descriptors.time
      outputsFun := fun input => by
        have run := descriptors.outputsFun input
        simpa only [id_eq,
          verifierTransitionStackRouteHeightDescriptorFrames_eq W k input]
          using run }
  let composed :=
    _root_.Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch structured
      affineUnaryTripleProgressionFamilyFrameStream_computableInPolyTime
  let result := Classical.choice composed
  exact
    { tm := result.tm
      inputAlphabet := result.inputAlphabet
      outputAlphabet := result.outputAlphabet
      time := result.time
      outputsFun := fun input => by
        have run := result.outputsFun input
        simpa only [Function.comp_apply, id_eq,
          verifierTransitionStackRouteHeightProgressionFrameStream] using run }

/-- A fixed polynomial-time TM2 executes all selected cell progressions
directly from the raw verifier input. -/
noncomputable def
    verifierTransitionStackRouteCellProgressionFrameStream_computableInPolyTime
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (k : W.machine.tm.K) :
    _root_.Turing.TM2ComputableInPolyTime id id
      (verifierTransitionStackRouteCellProgressionFrameStream W k) := by
  let descriptors :=
    verifierTransitionStackRouteCellDescriptorFrames_computableInPolyTime W k
  let structured : _root_.Turing.TM2ComputableInPolyTime id
      encodeAffineUnaryTripleProgressionFamily
      (verifierTransitionStackRouteCellProgressions W k) :=
    { tm := descriptors.tm
      inputAlphabet := descriptors.inputAlphabet
      outputAlphabet := descriptors.outputAlphabet
      time := descriptors.time
      outputsFun := fun input => by
        have run := descriptors.outputsFun input
        simpa only [id_eq,
          verifierTransitionStackRouteCellDescriptorFrames_eq W k input]
          using run }
  let composed :=
    _root_.Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch structured
      affineUnaryTripleProgressionFamilyFrameStream_computableInPolyTime
  let result := Classical.choice composed
  exact
    { tm := result.tm
      inputAlphabet := result.inputAlphabet
      outputAlphabet := result.outputAlphabet
      time := result.time
      outputsFun := fun input => by
        have run := result.outputsFun input
        simpa only [Function.comp_apply, id_eq,
          verifierTransitionStackRouteCellProgressionFrameStream] using run }

end CLRS.Chapter34.Turing.CookLevin


