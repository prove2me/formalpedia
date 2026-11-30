-- Prove2me | Definitions.hex_99.hex_21.Def_PricingWithTips3DM_3cd84b37957a30eb7c7d76c9
-- name    : PricingWithTips3DM_3cd84b37957a30eb7c7d76c9
-- status  : Definition
-- author  : @qmaai2907271020
-- created : 2026-10-23T03:19:21.112574+00:00
-- url     : https://prove2.me/theorems/99218e85-b0e5-46be-bab7-007ef80d33d7
-- title:
--   PricingWithTips 3DM dependency: CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.CookLevin.Circuitization.GeneratorTransitionRecursiveBranchDescriptorInterpreter
-- statement:
--   A private, kernel-checked dependency module used by the formal NP-hardness proof for three-dimensional matching and Theorems 4.1 and 4.2 of arXiv:2507.10872.
-- source:
--   https://github.com/tanktechnology/CLRS-Lean

import Definitions.hex_16.hex_1a.Def_PricingWithTips3DM_c101181cda2ded9319b876f7
import Definitions.hex_7f.hex_2a.Def_PricingWithTips3DM_9b572ed22b2a82c28ba2889a
import Definitions.hex_d2.hex_9b.Def_PricingWithTips3DM_6986319a00044f1dceca69fb
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false

/-!
# Executing recursive-branch descriptors with the fixed interpreter

The width written by the raw-input descriptor source is proved equal to the
actual recursive mux-view width.  This identifies its marked output stream
with the generic length-prefixed interpreter input, enabling physical
composition rather than a second branch-specific packet generator.
-/

noncomputable section

namespace CLRS.Chapter34.Turing.CookLevin

open PolyBuilder

@[simp] theorem transitionStmtRecursiveBranchMuxInvocationView_coordinates_length
    (tm : _root_.Turing.FinTM2) (seed : TransitionRowSeed)
    (labelOffset : TransitionAffineNat)
    (context : TransitionStmtAffineContext tm) (test : tm.σ → Bool)
    (whenTrue whenFalse : _root_.Turing.TM2.Stmt tm.Γ tm.Λ tm.σ)
    (hsupport : ∀ k,
      stmtPushSet tm (.branch test whenTrue whenFalse) k ⊆
        reachableAlphabet tm k) :
    (transitionStmtRecursiveBranchMuxInvocationView tm seed labelOffset
      context test whenTrue whenFalse hsupport).coordinates.length =
      cfgBitCount tm (workHeight tm seed.height) := by
  simp [transitionStmtRecursiveBranchMuxInvocationView,
    transitionStmtBranchMuxCoordinates]

/-- The generic self-described input for the aligned recursive view family is
the marked family of the existing concrete recursive-branch descriptor
source, byte for byte. -/
theorem verifierTransitionRecursiveBranchAlignedViewFamily_lengthPrefixedDescriptorFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) (labelOffset : TransitionAffineNat)
    (context : TransitionStmtAffineContext W.machine.tm)
    (test : W.machine.tm.σ → Bool)
    (whenTrue whenFalse : _root_.Turing.TM2.Stmt W.machine.tm.Γ
      W.machine.tm.Λ W.machine.tm.σ)
    (hsupport : ∀ k,
      stmtPushSet W.machine.tm (.branch test whenTrue whenFalse) k ⊆
        reachableAlphabet W.machine.tm k)
    (htrueBounds :
      (transitionStmtRecursivePlan W.machine.tm labelOffset
        (transitionStmtBranchTrueContext W.machine.tm context test) whenTrue
        (transitionStmtBranchTrueSupport W.machine.tm test whenTrue whenFalse
          hsupport)).UniformLinearRouteBounds W labelOffset)
    (hfalseBounds :
      (transitionStmtRecursivePlan W.machine.tm labelOffset
        (transitionStmtBranchFalseContext W.machine.tm context test whenTrue)
        whenFalse
        (transitionStmtBranchFalseSupport W.machine.tm test whenTrue whenFalse
          hsupport)).UniformLinearRouteBounds W labelOffset)
    (htruePadding : VerifierTransitionRecursiveStmtPadding W
      (transitionStmtBranchTrueContext W.machine.tm context test) whenTrue
      (transitionStmtBranchTrueSupport W.machine.tm test whenTrue whenFalse
        hsupport))
    (hfalsePadding : VerifierTransitionRecursiveStmtPadding W
      (transitionStmtBranchFalseContext W.machine.tm context test whenTrue)
      whenFalse
      (transitionStmtBranchFalseSupport W.machine.tm test whenTrue whenFalse
        hsupport)) :
    (verifierTransitionRecursiveBranchAlignedViewFamily W labelOffset context
      test whenTrue whenFalse hsupport htruePadding hfalsePadding input
      ).lengthPrefixedDescriptorFrames =
      encodeUnaryFrameMarkedRowFamily
        ((verifierTransitionRecursiveBranchSeedRowSource W labelOffset context
          test whenTrue whenFalse hsupport htrueBounds hfalseBounds).family
            input) := by
  rw [AlignedTransitionDispatchMuxInvocationViewFamily.lengthPrefixedDescriptorFrames_eq]
  unfold verifierTransitionRecursiveBranchAlignedViewFamily
    encodeUnaryFrameMarkedRowFamily
  rw [(verifierTransitionRecursiveBranchSeedRowSource W labelOffset context
    test whenTrue whenFalse hsupport htrueBounds hfalseBounds).rows_eq]
  unfold verifierTransitionRecursiveBranchViews
  rw [List.flatMap_map]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro seed hseed
  rw [verifierTransitionRecursiveBranchSeedRowSource_row]
  simp [transitionStmtRecursiveBranchLengthPrefixedNumericDescriptorRow,
    List.append_assoc]

/-- Retarget the existing raw-input descriptor source to the typed input of
the generic fixed interpreter. -/
noncomputable def
    verifierTransitionRecursiveBranchLengthPrefixedDescriptorFrames_computableInPolyTime
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (labelOffset : TransitionAffineNat)
    (context : TransitionStmtAffineContext W.machine.tm)
    (test : W.machine.tm.σ → Bool)
    (whenTrue whenFalse : _root_.Turing.TM2.Stmt W.machine.tm.Γ
      W.machine.tm.Λ W.machine.tm.σ)
    (hsupport : ∀ k,
      stmtPushSet W.machine.tm (.branch test whenTrue whenFalse) k ⊆
        reachableAlphabet W.machine.tm k)
    (htrueBounds :
      (transitionStmtRecursivePlan W.machine.tm labelOffset
        (transitionStmtBranchTrueContext W.machine.tm context test) whenTrue
        (transitionStmtBranchTrueSupport W.machine.tm test whenTrue whenFalse
          hsupport)).UniformLinearRouteBounds W labelOffset)
    (hfalseBounds :
      (transitionStmtRecursivePlan W.machine.tm labelOffset
        (transitionStmtBranchFalseContext W.machine.tm context test whenTrue)
        whenFalse
        (transitionStmtBranchFalseSupport W.machine.tm test whenTrue whenFalse
          hsupport)).UniformLinearRouteBounds W labelOffset)
    (htruePadding : VerifierTransitionRecursiveStmtPadding W
      (transitionStmtBranchTrueContext W.machine.tm context test) whenTrue
      (transitionStmtBranchTrueSupport W.machine.tm test whenTrue whenFalse
        hsupport))
    (hfalsePadding : VerifierTransitionRecursiveStmtPadding W
      (transitionStmtBranchFalseContext W.machine.tm context test whenTrue)
      whenFalse
      (transitionStmtBranchFalseSupport W.machine.tm test whenTrue whenFalse
        hsupport)) :
    _root_.Turing.TM2ComputableInPolyTime id
      AlignedTransitionDispatchMuxInvocationViewFamily.lengthPrefixedDescriptorFrames
      (verifierTransitionRecursiveBranchAlignedViewFamily W labelOffset context
        test whenTrue whenFalse hsupport htruePadding hfalsePadding) := by
  let source :=
    (verifierTransitionRecursiveBranchSeedRowSource W labelOffset context
      test whenTrue whenFalse hsupport htrueBounds hfalseBounds
      ).computableInPolyTime
  exact
    { tm := source.tm
      inputAlphabet := source.inputAlphabet
      outputAlphabet := source.outputAlphabet
      time := source.time
      outputsFun := fun input => by
        have run := source.outputsFun input
        rw [verifierTransitionRecursiveBranchAlignedViewFamily_lengthPrefixedDescriptorFrames
          W input labelOffset context test whenTrue whenFalse hsupport
          htrueBounds hfalseBounds htruePadding hfalsePadding]
        simpa only [id_eq] using run }

end CLRS.Chapter34.Turing.CookLevin


