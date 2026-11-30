-- Prove2me | Definitions.hex_f0.hex_8a.Def_PricingWithTips3DM_ed1da04e55c84fc3dcce3010
-- name    : PricingWithTips3DM_ed1da04e55c84fc3dcce3010
-- status  : Definition
-- author  : @qmaai2907271020
-- created : 2026-10-23T02:03:38.215015+00:00
-- url     : https://prove2.me/theorems/f08ac8cd-ae35-4c15-9834-910662686d12
-- title:
--   PricingWithTips 3DM dependency: CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.CookLevin.Circuitization.GeneratorTransitionDispatchMuxInvocationDescriptorLabelChannels
-- statement:
--   A private, kernel-checked dependency module used by the formal NP-hardness proof for three-dimensional matching and Theorems 4.1 and 4.2 of arXiv:2507.10872.
-- source:
--   https://github.com/tanktechnology/CLRS-Lean

import Definitions.hex_9f.hex_77.Def_PricingWithTips3DM_35a7147734983807078575c9
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false

/-!
# Concrete channel projections of dispatch-mux label packets

The label-packet contract is useful to a concrete controller only if its four
projections are the streams already produced by the four verified descriptor
pipelines.  This module proves those four equalities independently, keeping
the final controller file free of artifact-level semantic reasoning.
-/

noncomputable section

namespace CLRS.Chapter34.Turing.CookLevin

open PolyBuilder

/-- Selector-row projection of the structured label-packet family. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketSelectorFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) : List UnaryFrameSym :=
  (verifierTransitionRowSeeds W input).flatMap fun seed =>
    (transitionDispatchMuxDescriptorInvocationViews W.machine.tm seed).flatMap
      fun view => encodeUnaryFrame [view.selector] ++ [.frameEnd]

/-- Coordinate-row projection of the structured label-packet family. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketCoordinateFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) : List UnaryFrameSym :=
  (verifierTransitionRowSeeds W input).flatMap fun seed =>
    (transitionDispatchMuxDescriptorInvocationViews W.machine.tm seed).flatMap
      fun view =>
        transitionDispatchMuxCoordinateRowFrames view.coordinates ++
          [.frameEnd]

/-- True-arm-row projection of the structured label-packet family. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketTrueFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) : List UnaryFrameSym :=
  (verifierTransitionRowSeeds W input).flatMap fun seed =>
    (transitionDispatchMuxDescriptorInvocationViews W.machine.tm seed).flatMap
      fun view => encodeUnaryFrame view.whenTrue ++ [.frameEnd]

/-- False-arm-row projection of the structured label-packet family. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketFalseFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) : List UnaryFrameSym :=
  (verifierTransitionRowSeeds W input).flatMap fun seed =>
    (transitionDispatchMuxDescriptorInvocationViews W.machine.tm seed).flatMap
      fun view => encodeUnaryFrame view.whenFalse ++ [.frameEnd]

/-- The selector projection is exactly the output of the concrete routed
selector-label pipeline. -/
theorem
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketSelectorFrames_eq
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) :
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketSelectorFrames
        W input =
      verifierTransitionDispatchMuxInvocationDescriptorSelectorLabelFrames
        W input := by
  rw [
    verifierTransitionDispatchMuxInvocationDescriptorSelectorLabelFrames_eq_semantic]
  unfold
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketSelectorFrames
  apply List.flatMap_congr
  intro seed hseed
  rw [transitionDispatchMuxDescriptorInvocationViews_eq_artifacts
    W input seed hseed]
  rw [List.flatMap_map]
  have hselectors := transitionDispatchArtifactsFromSeed_selectors
    W.machine.tm seed
  have hframes := congrArg
    (List.flatMap fun selector =>
      encodeUnaryFrame [selector] ++ [.frameEnd]) hselectors
  rw [List.flatMap_map] at hframes
  simpa [TransitionDispatchLabelArtifact.muxInvocationView,
    Function.comp_def] using hframes

/-- The coordinate projection is exactly the output of the concrete routed
coordinate-label pipeline. -/
theorem
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketCoordinateFrames_eq
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) :
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketCoordinateFrames
        W input =
      verifierTransitionDispatchMuxInvocationDescriptorCoordinateLabelFrames
        W input := by
  rw [
    verifierTransitionDispatchMuxInvocationDescriptorCoordinateLabelFrames_eq_layouts]
  unfold
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketCoordinateFrames
  apply List.flatMap_congr
  intro seed hseed
  rw [transitionDispatchMuxDescriptorInvocationViews_eq_artifacts
    W input seed hseed]
  rw [List.flatMap_map]
  have hcoordinates := transitionDispatchArtifactsFromSeed_muxCoordinateRows
    W.machine.tm seed
  have hframes := congrArg
    (List.flatMap fun coordinates =>
      transitionDispatchMuxCoordinateRowFrames coordinates ++ [.frameEnd])
    hcoordinates
  simpa [TransitionDispatchLabelArtifact.muxInvocationView,
    Function.comp_def, List.flatMap_map] using hframes

/-- The true-arm projection is exactly the output of the concrete routed and
executed true-label pipeline. -/
theorem
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketTrueFrames_eq
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) :
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketTrueFrames
        W input =
      verifierTransitionDispatchMuxInvocationDescriptorTrueLabelFrames
        W input := by
  rw [
    verifierTransitionDispatchMuxInvocationDescriptorTrueLabelFrames_eq_semantic]
  unfold
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketTrueFrames
  apply List.flatMap_congr
  intro seed hseed
  rw [transitionDispatchMuxDescriptorInvocationViews_eq_artifacts
    W input seed hseed]
  rw [List.flatMap_map]
  have hrows := transitionDispatchArtifactsFromSeed_trueArmRows
    W.machine.tm seed
  have hframes := congrArg
    (List.flatMap fun row => encodeUnaryFrame row ++ [.frameEnd]) hrows
  rw [List.flatMap_map] at hframes
  simpa [TransitionDispatchLabelArtifact.muxInvocationView,
    Function.comp_def] using hframes

/-- The false-arm projection is exactly the output of the concrete routed and
executed false-label pipeline. -/
theorem
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketFalseFrames_eq
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) :
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketFalseFrames
        W input =
      verifierTransitionDispatchMuxInvocationDescriptorFalseLabelFrames
        W input := by
  rw [
    verifierTransitionDispatchMuxInvocationDescriptorFalseLabelFrames_eq_semantic]
  unfold
    verifierTransitionDispatchMuxInvocationDescriptorLabelPacketFalseFrames
  apply List.flatMap_congr
  intro seed hseed
  rw [transitionDispatchMuxDescriptorInvocationViews_eq_artifacts
    W input seed hseed]
  rw [List.flatMap_map]
  have hrows := transitionDispatchArtifactsFromSeed_falseArmRows
    W.machine.tm seed
  have hframes := congrArg
    (List.flatMap fun row => encodeUnaryFrame row ++ [.frameEnd]) hrows
  rw [List.flatMap_map] at hframes
  simpa [TransitionDispatchLabelArtifact.muxInvocationView,
    Function.comp_def] using hframes

end CLRS.Chapter34.Turing.CookLevin


