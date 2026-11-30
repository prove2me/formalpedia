-- Prove2me | Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:30:45.625946+00:00
-- url     : https://prove2.me/theorems/48b7eae1-8264-5f62-b873-c8679e741245
-- title:
--   Kernel Diagonal Of Decay Threshold
-- statement:
--   Definitions and structural lemmas for Kernel Diagonal Of Decay Threshold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfDecayThreshold.lean

import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
def rrk_Psi {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G) (φ : G → ℂ) (z : G) : ℝ≥0∞ :=
  ∫⁻ g, ‖φ g‖ₑ * ‖φ (g⁻¹ * z)‖ₑ ∂μ
section Abs
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G}
  [μ.IsMulLeftInvariant] {Γ : Subgroup G} [Countable Γ] {D : Set G} {φ : G → ℂ}
end Abs
def ConvDec (X : CData) (q₀ : ℕ) (h' : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ z : X.I.GA,
    rrk_Psi (X.I.muA X.μf) X.φ z ≤
      ENNReal.ofReal (M * ∏ v, Real.exp (-(Formalism.HermitianLatticeCounting.S7.decExp h' q₀ (cartanDistance (X.I.ε v) (z.1 v))))) ∧
    (rrk_Psi (X.I.muA X.μf) X.φ z ≠ 0 → z.2 ∈ X.I.Kset)
def AllCount (X : CData) (B : ℝ) : Prop :=
  ∀ᵐ x ∂X.μ, ∃ Ac : ℝ, 0 ≤ Ac ∧ ∀ r : InfinitePlace X.I.F → ℝ, (∀ v, 0 ≤ r v) → ∀ S : Finset X.I.GFset,
    (∀ γ ∈ S, (x⁻¹ * (γ : X.I.GA) * x).2 ∈ X.I.Kset ∧ ∀ v, X.dist x γ v ≤ r v) →
    (S.card : ℝ) ≤ Ac * Real.exp (B * ∑ v, r v)
def ConvDecay (X : CData) (q₀ : ℕ) (h' : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ z : X.I.GA,
    rrk_Psi (X.I.muA X.μf) X.φ z ≤
      ENNReal.ofReal (M * ∏ v, Real.exp (-(Formalism.HermitianLatticeCounting.S7.decExp h' q₀ (cartanDistance (X.I.ε v) (z.1 v)))))
end Formalism.MainNotions.LeviCoordinates
end


