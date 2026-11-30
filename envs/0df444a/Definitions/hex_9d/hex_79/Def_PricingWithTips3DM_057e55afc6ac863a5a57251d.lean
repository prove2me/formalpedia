-- Prove2me | Definitions.hex_9d.hex_79.Def_PricingWithTips3DM_057e55afc6ac863a5a57251d
-- name    : PricingWithTips3DM_057e55afc6ac863a5a57251d
-- status  : Definition
-- author  : @qmaai2907271020
-- created : 2026-10-23T02:23:38.802134+00:00
-- url     : https://prove2.me/theorems/9d79a41d-466a-4c60-a422-d440ce1ebd49
-- title:
--   PricingWithTips 3DM dependency: CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.CookLevin.Circuitization.GeneratorTransitionDispatchMuxInvocationLabelMajorTrueProgressionFrames
-- statement:
--   A private, kernel-checked dependency module used by the formal NP-hardness proof for three-dimensional matching and Theorems 4.1 and 4.2 of arXiv:2507.10872.
-- source:
--   https://github.com/tanktechnology/CLRS-Lean

import Definitions.hex_3c.hex_77.Def_PricingWithTips3DM_d31d920ac0b45f37a1290211
import Definitions.hex_18.hex_eb.Def_PricingWithTips3DM_9ed2e1b01c648a6c3172030d
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false

/-!
# Interpreting label-major true-arm descriptor rows

The label-major source exposes adjacent eight-field true-arm blocks.  This
module runs the established fixed-width interpreter directly after that new
physical source: it restores block boundaries, removes the verifier-fixed
leading drop amount, and exposes the ordinary seven-field affine progression
family.

The final equality is byte-for-byte, but the polynomial-time witness below is
not borrowed from the older four-way route: its first component is the
label-major true-row selector proved in the preceding module.
-/

noncomputable section

namespace CLRS.Chapter34.Turing.CookLevin

open PolyBuilder

/-- Mark each adjacent label-major true-arm descriptor block. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationLabelMajorTruePacketFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) : List UnaryFrameSym :=
  rewriteUnaryFrameFixedWidthPackets 8 (by omega)
    (verifierTransitionDispatchMuxInvocationLabelMajorTrueFrames W input)

/-- Restore ordinary row separators inside every marked eight-field block. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationLabelMajorTrueNormalizedPacketFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) : List UnaryFrameSym :=
  restoreUnaryFrameFixedWidthPacketSeparators
    (verifierTransitionDispatchMuxInvocationLabelMajorTruePacketFrames W input)

/-- Delete the leading prefix-drop amount from every true-arm block. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationLabelMajorTrueDroppedPacketFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) : List UnaryFrameSym :=
  rewriteUnaryFrameFixedPrefixDrop 1
    (verifierTransitionDispatchMuxInvocationLabelMajorTrueNormalizedPacketFrames
      W input)

/-- Expose the canonical adjacent seven-field affine progression family. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationLabelMajorTrueProgressionFrames
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) : List UnaryFrameSym :=
  unmarkAffineUnaryTripleProgressionRows
    (verifierTransitionDispatchMuxInvocationLabelMajorTrueDroppedPacketFrames
      W input)

/-- The label-major interpreter reaches exactly the established semantic
progression stream. -/
theorem
    verifierTransitionDispatchMuxInvocationLabelMajorTrueProgressionFrames_eq
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L)
    (input : List Γ) :
    verifierTransitionDispatchMuxInvocationLabelMajorTrueProgressionFrames
        W input =
      encodeAffineUnaryTripleProgressionFamily
        (verifierTransitionDispatchMuxInvocationDescriptorTrueRawProgressions
          W input) := by
  rw [show
      verifierTransitionDispatchMuxInvocationLabelMajorTrueProgressionFrames
          W input =
        verifierTransitionDispatchMuxInvocationDescriptorTrueProgressionFrames
          W input by
      unfold
        verifierTransitionDispatchMuxInvocationLabelMajorTrueProgressionFrames
        verifierTransitionDispatchMuxInvocationLabelMajorTrueDroppedPacketFrames
        verifierTransitionDispatchMuxInvocationLabelMajorTrueNormalizedPacketFrames
        verifierTransitionDispatchMuxInvocationLabelMajorTruePacketFrames
        verifierTransitionDispatchMuxInvocationDescriptorTrueProgressionFrames
        verifierTransitionDispatchMuxInvocationDescriptorTrueDroppedPacketFrames
        verifierTransitionDispatchMuxInvocationDescriptorTrueNormalizedPacketFrames
        verifierTransitionDispatchMuxInvocationDescriptorTruePacketFrames
      rw [verifierTransitionDispatchMuxInvocationLabelMajorTrueFrames_eq_existing]]
  exact
    verifierTransitionDispatchMuxInvocationDescriptorTrueProgressionFrames_eq
      W input

/-- Fixed-width marking remains polynomial-time from the label-major source. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationLabelMajorTruePacketFrames_computableInPolyTime
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L) :
    _root_.Turing.TM2ComputableInPolyTime id id
      (verifierTransitionDispatchMuxInvocationLabelMajorTruePacketFrames W) := by
  let composed :=
    _root_.Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch
      (verifierTransitionDispatchMuxInvocationLabelMajorTrueFrames_computableInPolyTime
        W)
      (unaryFrameFixedWidthPacketMark_computableInPolyTime 8 (by omega))
  change _root_.Turing.TM2ComputableInPolyTime id id
    (fun input => rewriteUnaryFrameFixedWidthPackets 8 (by omega)
      (verifierTransitionDispatchMuxInvocationLabelMajorTrueFrames W input))
  simpa [Function.comp_def,
    verifierTransitionDispatchMuxInvocationLabelMajorTruePacketFrames] using
      Classical.choice composed

/-- Separator restoration remains polynomial-time from the raw word. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationLabelMajorTrueNormalizedPacketFrames_computableInPolyTime
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L) :
    _root_.Turing.TM2ComputableInPolyTime id id
      (verifierTransitionDispatchMuxInvocationLabelMajorTrueNormalizedPacketFrames
        W) := by
  let composed :=
    _root_.Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch
      (verifierTransitionDispatchMuxInvocationLabelMajorTruePacketFrames_computableInPolyTime
        W)
      restoreUnaryFrameFixedWidthPacketSeparators_computableInPolyTime
  change _root_.Turing.TM2ComputableInPolyTime id id
    (fun input => restoreUnaryFrameFixedWidthPacketSeparators
      (verifierTransitionDispatchMuxInvocationLabelMajorTruePacketFrames
        W input))
  simpa [Function.comp_def,
    verifierTransitionDispatchMuxInvocationLabelMajorTrueNormalizedPacketFrames]
    using Classical.choice composed

/-- Fixed-prefix deletion remains polynomial-time from the raw word. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationLabelMajorTrueDroppedPacketFrames_computableInPolyTime
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L) :
    _root_.Turing.TM2ComputableInPolyTime id id
      (verifierTransitionDispatchMuxInvocationLabelMajorTrueDroppedPacketFrames
        W) := by
  let composed :=
    _root_.Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch
      (verifierTransitionDispatchMuxInvocationLabelMajorTrueNormalizedPacketFrames_computableInPolyTime
        W)
      (unaryFrameFixedPrefixDrop_computableInPolyTime 1)
  change _root_.Turing.TM2ComputableInPolyTime id id
    (fun input => rewriteUnaryFrameFixedPrefixDrop 1
      (verifierTransitionDispatchMuxInvocationLabelMajorTrueNormalizedPacketFrames
        W input))
  simpa [Function.comp_def,
    verifierTransitionDispatchMuxInvocationLabelMajorTrueDroppedPacketFrames]
    using Classical.choice composed

set_option maxHeartbeats 600000

/-- The complete eight-to-seven-field interpretation is one concrete
polynomial-time TM2 whose source is the label-major true channel. -/
noncomputable def
    verifierTransitionDispatchMuxInvocationLabelMajorTrueProgressionFrames_computableInPolyTime
    {Γ : Type} {L : Language Γ} (W : VerifierWitness L) :
    _root_.Turing.TM2ComputableInPolyTime id id
      (verifierTransitionDispatchMuxInvocationLabelMajorTrueProgressionFrames
        W) := by
  let composed :=
    _root_.Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch
      (verifierTransitionDispatchMuxInvocationLabelMajorTrueDroppedPacketFrames_computableInPolyTime
        W)
      unmarkAffineUnaryTripleProgressionRows_computableInPolyTime
  change _root_.Turing.TM2ComputableInPolyTime id id
    (fun input => unmarkAffineUnaryTripleProgressionRows
      (verifierTransitionDispatchMuxInvocationLabelMajorTrueDroppedPacketFrames
        W input))
  simpa [Function.comp_def,
    verifierTransitionDispatchMuxInvocationLabelMajorTrueProgressionFrames]
    using Classical.choice composed

end CLRS.Chapter34.Turing.CookLevin


