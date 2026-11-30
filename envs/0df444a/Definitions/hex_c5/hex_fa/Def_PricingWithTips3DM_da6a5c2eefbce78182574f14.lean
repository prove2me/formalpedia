-- Prove2me | Definitions.hex_c5.hex_fa.Def_PricingWithTips3DM_da6a5c2eefbce78182574f14
-- name    : PricingWithTips3DM_da6a5c2eefbce78182574f14
-- status  : Definition
-- author  : @qmaai2907271020
-- created : 2026-10-23T01:36:23.608007+00:00
-- url     : https://prove2.me/theorems/c5fa12f5-3010-4baa-b68d-81ec8917a684
-- title:
--   PricingWithTips 3DM dependency: CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.CookLevin.Circuitization.GeneratorTransitionDispatchMuxInvocationDescriptorTrueProgressionExecute
-- statement:
--   A private, kernel-checked dependency module used by the formal NP-hardness proof for three-dimensional matching and Theorems 4.1 and 4.2 of arXiv:2507.10872.
-- source:
--   https://github.com/tanktechnology/CLRS-Lean

import Definitions.hex_18.hex_eb.Def_PricingWithTips3DM_9ed2e1b01c648a6c3172030d
import Definitions.hex_45.hex_4c.Def_PricingWithTips3DM_de2e6407b314c9556d15b15e
import Definitions.hex_6e.hex_a5.Def_PricingWithTips3DM_67ff4284cdf463378361fdad
import Definitions.hex_b8.hex_bb.Def_PricingWithTips3DM_a701e545029a9a1a550fbcfb
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false

/-!
# Executing routed true-arm progression descriptors

The preceding physical interpreter recovers the ordinary seven-field affine
progression family stored in the routed true-arm channel.  This module feeds
that exact byte stream to the generic fixed-group progression executor with
group size one and projects each triple row to its first coordinate.

Consequently every original true-arm affine span becomes one independently
marked unary value row.  Those boundaries are retained for the next fixed
periodic prefix-drop pass.
-/

noncomputable section

namespace CLRS.Chapter34.Turing.CookLevin

open PolyBuilder

/-- First-coordinate rows of all raw true-arm progressions belonging to one
transition seed. -/
noncomputable def transitionDispatchTrueArmSpanRawValueRows
    (tm : _root_.Turing.FinTM2) (seed : TransitionRowSeed) :
    List (List Nat) :=
  (transitionDispatchTrueArmSpanRawProgressions tm seed).map
    transitionProgressionFirstValues

/-- One complete fixed row period for every transition seed. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationDescriptorTrueRawValueRowGroups
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) : List (List (List Nat)) :=
  (verifierTransitionRowSeeds W input).map
    (transitionDispatchTrueArmSpanRawValueRows W.machine.tm)

private theorem fixedGroupZeroFirstFrameStream
    (progressions : List AffineUnaryTripleProgression) :
    affineUnaryTripleProgressionFixedGroupFirstFrameStream 0 progressions =
      progressions.flatMap fun progression =>
        encodeUnaryFrame (transitionProgressionFirstValues progression) ++
          [.frameEnd] := by
  induction progressions with
  | nil => rfl
  | cons progression rest ih =>
      simp only [affineUnaryTripleProgressionFixedGroupFirstFrameStream,
        affineUnaryTripleProgressionFixedGroupFirstFrameStreamFrom,
        List.flatMap_cons]
      change encodeUnaryFrame (transitionProgressionFirstValues progression) ++
          .frameEnd ::
            affineUnaryTripleProgressionFixedGroupFirstFrameStream 0 rest = _
      rw [ih]
      simp [List.append_assoc]

/-- Execute every recovered descriptor as its own marked triple-row group and
retain only the first coordinate. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationDescriptorTrueRawMarkedFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) : List UnaryFrameSym :=
  projectUnaryTripleGroupFirst
    (affineUnaryTripleProgressionFixedGroupFrameStream 0
      (verifierTransitionDispatchMuxInvocationDescriptorTrueRawProgressions
        W input))

/-- The physical execution result is exactly the complete marked-row family
expected by the periodic prefix-drop controller. -/
theorem
    verifierTransitionDispatchMuxInvocationDescriptorTrueRawMarkedFrames_eq
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) :
    verifierTransitionDispatchMuxInvocationDescriptorTrueRawMarkedFrames
        W input =
      encodeUnaryFramePeriodicPrefixDropInput
        (verifierTransitionDispatchMuxInvocationDescriptorTrueRawValueRowGroups
          W input) := by
  unfold
    verifierTransitionDispatchMuxInvocationDescriptorTrueRawMarkedFrames
  rw [projectUnaryTripleGroupFirst_fixedGroupStream]
  rw [fixedGroupZeroFirstFrameStream]
  unfold
    verifierTransitionDispatchMuxInvocationDescriptorTrueRawProgressions
    verifierTransitionDispatchMuxInvocationDescriptorTrueRawValueRowGroups
    transitionDispatchTrueArmSpanRawValueRows
    encodeUnaryFramePeriodicPrefixDropInput
  simp [List.flatMap_map, List.flatMap_assoc]

/-- The routed descriptor recovery, singleton-group execution, and first
coordinate projection form one concrete polynomial-time TM2. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationDescriptorTrueRawMarkedFrames_computableInPolyTime
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L) :
    _root_.Turing.TM2ComputableInPolyTime id id
      (verifierTransitionDispatchMuxInvocationDescriptorTrueRawMarkedFrames W) := by
  let descriptors :=
    verifierTransitionDispatchMuxInvocationDescriptorTrueProgressionFrames_computableInPolyTime
      W
  let structured : _root_.Turing.TM2ComputableInPolyTime id
      encodeAffineUnaryTripleProgressionFamily
      (verifierTransitionDispatchMuxInvocationDescriptorTrueRawProgressions W) :=
    { tm := descriptors.tm
      inputAlphabet := descriptors.inputAlphabet
      outputAlphabet := descriptors.outputAlphabet
      time := descriptors.time
      outputsFun := fun input => by
        have run := descriptors.outputsFun input
        simpa only [id_eq,
          verifierTransitionDispatchMuxInvocationDescriptorTrueProgressionFrames_eq
            W input] using run }
  let executed :=
    _root_.Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch structured
      (affineUnaryTripleProgressionFixedGroupFrameStream_computableInPolyTime 0)
  let projected :=
    _root_.Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch
      (Classical.choice executed)
      projectUnaryTripleGroupFirst_computableInPolyTime
  let result := Classical.choice projected
  exact
    { tm := result.tm
      inputAlphabet := result.inputAlphabet
      outputAlphabet := result.outputAlphabet
      time := result.time
      outputsFun := fun input => by
        have run := result.outputsFun input
        simpa only [Function.comp_apply, id_eq,
          verifierTransitionDispatchMuxInvocationDescriptorTrueRawMarkedFrames]
          using run }

end CLRS.Chapter34.Turing.CookLevin


