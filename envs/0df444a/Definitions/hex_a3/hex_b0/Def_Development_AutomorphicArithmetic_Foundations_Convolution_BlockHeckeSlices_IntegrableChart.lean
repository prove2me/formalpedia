-- Prove2me | Definitions.hex_a3.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_IntegrableChart
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_IntegrableChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:48:20.154813+00:00
-- url     : https://prove2.me/theorems/a3b0dbe4-2694-52ec-bb1d-bd03461306d1
-- title:
--   Integrable Chart
-- statement:
--   Definitions and structural lemmas for Integrable Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/IntegrableChart.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.ConstTermSmooth UpperTheory.V.Cm
open scoped ContDiff
namespace UpperTheory.ConvolutionTheory.BW.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (p : Y → GA E a) (w : Y → ℂ)
def avg (F : GA E a → ℂ) (g : GA E a) : ℂ := ∫ y, F (p y * g) * w y ∂ν
structure Cls (Gd : Sm E a → Prop) : Prop where
  lie : ∀ F X, Gd F → Gd (lie E a X F)
  meas : ∀ F, Gd F → ∀ g, AEStronglyMeasurable (fun y => F.1 (p y * g) * w y) ν
  bdd : ∀ F, Gd F → ∀ K : Set (GA E a), IsCompact K → ∃ C : ℝ, ∀ y, ∀ g ∈ K, ‖F.1 (p y * g) * w y‖ ≤ C
variable {ν p w} {Gd : Sm E a → Prop} [IsFiniteMeasure ν]
end UpperTheory.ConvolutionTheory.BW.SliceClasses


