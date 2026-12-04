-- Prove2me | Definitions.hex_ca.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_CuspDecayHeights_CuspDecay
-- name    : Development_WeilBound_RepresentationTheoryGL_TwistedFactors_CuspDecayHeights_CuspDecay
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:09:03.144479+00:00
-- url     : https://prove2.me/theorems/ca8d2d59-2323-5102-adad-4df766946642
-- title:
--   Cusp Decay
-- statement:
--   Definitions and structural lemmas for Cusp Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/CuspDecayHeights/CuspDecay.lean

import Definitions.hex_9c.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_CuspDecayHeights_HeightLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
namespace PositivityTheory.Rg.Tf.Core
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
def PolyBd (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (a : CC K n) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ (φ : L2 μ) (x : G1 K n), ‖rconv (Gam K n) μ a φ x‖ ≤ C * qht x ^ N * ‖φ‖
def CuspDecay (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (a : CC K n) : Prop :=
  ∀ N' : ℕ, ∃ C : ℝ, ∀ φ ∈ cuspidalL2 μ, ∀ x : G1 K n,
    ‖rconv (Gam K n) μ a φ x‖ ≤ C * (qht x ^ N')⁻¹ * ‖φ‖
def Kern : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (θ : Twist μ)
    (a g : CC K n), PolyBd μ a → CuspDecay μ a → PolyBd μ (CuspidalProjection.ccStar g) →
    ∀ N' : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ (f : CC K n) (M : L2 μ →L[ℂ] L2 μ) (Z : ℝ), 1 ≤ Z →
      M ∘L Pc μ = Pc μ ∘L M → Rop μ f = Rop μ a ∘L M ∘L Rop μ g →
      (∀ x : G1 K n, Z < qht x → twK θ f x = 0) →
      ‖twInt θ f - cuspTr μ θ f‖ ≤
        C * Z ^ N * ‖M ∘L (ContinuousLinearMap.id ℂ (L2 μ) - Pc μ)‖ + C * (Z ^ N')⁻¹ * ‖M‖
end PositivityTheory.Rg.Tf.Core


