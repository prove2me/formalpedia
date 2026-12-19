-- Prove2me | Definitions.hex_9d.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapRDefs
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapRDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:45:37.802662+00:00
-- url     : https://prove2.me/theorems/9db79c01-47d1-5de0-a613-2b504f61ab48
-- title:
--   Cap RDefs
-- statement:
--   Definitions and structural lemmas for Cap RDefs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CapRDefs.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GlobalTheory.CuspRep
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
namespace UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
abbrev onQ (h : GA E r → ℂ) (y : RightCosetSpace (rationalGLOne E r)) : ℂ := h ((Quotient.out y : normOneGL E r) : GA E r)
abbrev muQ (E : Type) [Field E] [NumberField E] (r : ℕ) : Measure (RightCosetSpace (rationalGLOne E r)) :=
  quotientMeasure (rationalGLOne E r) (mu1 E r)
def pr (Φ f : GA E r → ℂ) : ℂ := ∫ y, onQ Φ y * starRingEnd ℂ (onQ f y) ∂muQ E r
def j0 (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r : ℕ) : Module.End ℂ (Sm E r) :=
  ((r * Module.finrank ℚ E : ℕ) : ℂ)⁻¹ • ∑ τ : E →+* ℂ, ∑ i : Fin r, Eop τ i i
end UpperTheory.ConvolutionTheory.BW


