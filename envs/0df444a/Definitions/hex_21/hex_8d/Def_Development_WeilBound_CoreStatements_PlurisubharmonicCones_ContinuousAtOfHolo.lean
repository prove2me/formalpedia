-- Prove2me | Definitions.hex_21.hex_8d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContinuousAtOfHolo
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContinuousAtOfHolo
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:48:13.129744+00:00
-- url     : https://prove2.me/theorems/218d74e0-5241-5931-82e7-0b608961a6d8
-- title:
--   Continuous At Of Holo
-- statement:
--   Definitions and structural lemmas for Continuous At Of Holo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ContinuousAtOfHolo.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_eb.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PParametricCircleIntegralAnalytic
import Definitions.hex_98.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviChartRegularityStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
namespace LevelTowerAlt.Charts
section Good
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {n : ℕ}
structure Good (P : Ideal (MRing J)) (γ : (Fin n → ℂ) → (Σ k, J k) → ℂ) : Prop where
  an : AnalyticOnNhd ℂ γ (ball 0 1)
  mem : ∀ t ∈ ball (0 : Fin n → ℂ) 1, γ t ∈ mcPts P
  inj : ∀ t ∈ ball (0 : Fin n → ℂ) 1, ∀ t' ∈ ball (0 : Fin n → ℂ) 1,
    ∀ c : K → ℂ, (∀ k, c k ≠ 0) → γ t = torusSmul c (γ t') → t = t'
  loc : ∀ t₀ ∈ ball (0 : Fin n → ℂ) 1, ∃ (V : Set ((Σ k, J k) → ℂ)) (T : ((Σ k, J k) → ℂ) → Fin n → ℂ),
    IsOpen V ∧ γ t₀ ∈ V ∧ AnalyticOnNhd ℂ T V ∧ T (γ t₀) = t₀ ∧
      ∀ z ∈ V ∩ mcPts P, T z ∈ ball 0 1 ∧ ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ z = torusSmul c (γ (T z))
variable {P : Ideal (MRing J)} {γ : (Fin n → ℂ) → (Σ k, J k) → ℂ}
def cj (γ : (Fin n → ℂ) → (Σ k, J k) → ℂ) : (Fin n → ℂ) → (Σ k, J k) → ℂ := fun t => conjVec (γ (star t))
end Good
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W} (M : XModel D) {γ : (Fin D.n → ℂ) → (Σ k, J k) → ℂ}
end LevelTowerAlt.Charts


