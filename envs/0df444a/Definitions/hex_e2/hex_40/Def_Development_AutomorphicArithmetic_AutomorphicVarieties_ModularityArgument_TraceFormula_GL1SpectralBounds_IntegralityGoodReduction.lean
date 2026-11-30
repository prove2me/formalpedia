-- Prove2me | Definitions.hex_e2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_IntegralityGoodReduction
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_IntegralityGoodReduction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T17:12:09.166009+00:00
-- url     : https://prove2.me/theorems/e24006ad-a535-5ed0-b838-a4f553096ae5
-- title:
--   Integrality Good Reduction
-- statement:
--   Definitions and structural lemmas for Integrality Good Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL1SpectralBounds/IntegralityGoodReduction.lean

import Definitions.hex_17.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_NewtonLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.RgJS
namespace UpperTheory.V.Z.Tf.GOne
open Classical in

def ExtId : Prop := ForSys fun q X _ A => ∀ x y : X, ∃ F : ℂ → ℂ, (∀ σ : ℝ, 0 < σ → AnalyticAt ℂ F σ) ∧
  ∀ σ : ℝ, 1 < σ → F σ = (if x = y then (σ : ℂ) - 1 else 1) * Complex.exp (∑' p, lterm q (A x) (A y) σ p)
def LogTwo : Prop := ForSys fun q X _ A => ∀ x : X, ∃ C : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  |(∑' p, lterm q (A x) (A x) σ p).re + Real.log (σ - 1)| ≤ C
def CrossUp : Prop := ForSys fun q X _ A => ∀ x y : X, x ≠ y → ∃ C : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  (∑' p, lterm q (A x) (A y) σ p).re ≤ C
def PartCS : Prop := ForSys fun q X _ A => ∀ (x y : X) (I : Set _) (σ : ℝ), 1 < σ →
  ‖∑' p : {p : _ × ℕ // p.1 ∈ I}, lterm q (A x) (A y) σ p.1‖ ^ 2 ≤
    (∑' p : {p : _ × ℕ // p.1 ∈ I}, lterm q (A x) (A x) σ p.1).re * (∑' p, lterm q (A y) (A y) σ p).re
def ThinBd : Prop := ForSys fun q X _ A => ∀ (x : X) (I : Set _), (∀ w a, ‖A x w a‖ = 1) →
  (Summable fun w : I => (q w : ℝ)⁻¹) → ∃ C : ℝ, ∀ σ : ℝ, 1 < σ →
    ‖∑' p : {p : _ × ℕ // p.1 ∈ I}, lterm q (A x) (A x) σ p.1‖ ≤ C
def AbsSplit : Prop := ForSys fun q X _ A => ∀ (x : X) (I : Set _), (∀ w a, ‖A x w a‖ = 1) →
  (Summable fun w : I => (q w : ℝ)⁻¹) → ∀ (J : Type) [Fintype J] (y : J → X),
    (∀ w ∉ I, ∀ k : ℕ, ∑ a, A x w a ^ k = ∑ j, ∑ b, A (y j) w b ^ k) → ∃ j, y j = x
end UpperTheory.V.Z.Tf.GOne
end


