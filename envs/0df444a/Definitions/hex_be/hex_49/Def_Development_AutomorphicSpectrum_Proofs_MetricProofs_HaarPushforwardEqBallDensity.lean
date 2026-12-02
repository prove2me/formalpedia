-- Prove2me | Definitions.hex_be.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HaarPushforwardEqBallDensity
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_HaarPushforwardEqBallDensity
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:10:11.87235+00:00
-- url     : https://prove2.me/theorems/be498f92-2513-5016-af99-6d2b0fe8a36a
-- title:
--   Haar Pushforward Eq Ball Density
-- statement:
--   Definitions and structural lemmas for Haar Pushforward Eq Ball Density, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HaarPushforwardEqBallDensity.lean

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_36.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantStabCompact
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8a.hex_13.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityOfBallPotentialStatement
import Definitions.hex_12.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariablesStatement
import Theorems.hex_1d.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_CuspTieOn_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
open scoped Pointwise NNReal
open Measure
section Abstract
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
def translHomeo {π : G → X} (hs : Function.Surjective π) {T : G → X → X} (hT : ∀ a, Continuous (T a))
    (hπ : ∀ a b, π (a * b) = T a (π b)) (a : G) : X ≃ₜ X where
  toFun := T a
  invFun := T a⁻¹
  left_inv x := by
    obtain ⟨b, rfl⟩ := hs x
    rw [← hπ, ← hπ, inv_mul_cancel_left]
  right_inv x := by
    obtain ⟨b, rfl⟩ := hs x
    rw [← hπ, ← hπ, mul_inv_cancel_left]
  continuous_toFun := hT a
  continuous_invFun := hT a⁻¹
end Abstract
section Measure
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
end Measure
section Ball
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ} (q : Ψ × Fin j × Fin j' ≃ Fin n)
open scoped ComplexOrder
def ballMeas : Measure (Fin n → ℂ) :=
  (volume.restrict (ballDom q)).withDensity fun t => ENNReal.ofReal (ballDens q t)
end Ball
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ]
end Main
end GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas


