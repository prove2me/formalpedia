-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.CuspMeanBound.htInterior_and_htBoundary_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:57:08.122274+00:00
-- url     : https://prove2.me/submissions/a5d00698-e052-4f98-9292-7376ab5db2c0

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_f9.hex_6b.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_CuspMeanBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.CuspMeanBound
open NumberField Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {Dc : ComponentData II Ψ K J Ω W} (Hd : HodgeData Dc)
variable {w : ((Σ k, J k) → ℂ) → ℝ} {M : XModel Dc} (S : BoundedRegularisationSetting M Dc.Xo Hd.aMu w)
namespace GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.CuspMeanBound
theorem _root_.solution (Ch rd Lval : ℝ) :
    HtInterior Hd S Ch rd Lval ∧ HtBoundary Hd S Ch rd Lval ↔ HtLower Hd S Ch rd Lval fun _ => True := by
  constructor
  · rintro ⟨h₁, h₂⟩ B p q hB hp hq
    filter_upwards [h₁ B p q hB hp hq, h₂ B p q hB hp hq] with t a b Q hQ hP _
    by_cases h : ∃ z ∈ mcPts Q, z ∈ Dc.Bd
    · exact b Q hQ hP h
    · exact a Q hQ hP fun z hz hb => h ⟨z, hz, hb⟩
  · intro h
    exact ⟨fun B p q hB hp hq => (h B p q hB hp hq).mono fun _ a Q hQ hP _ => a Q hQ hP trivial,
      fun B p q hB hp hq => (h B p q hB hp hq).mono fun _ a Q hQ hP _ => a Q hQ hP trivial⟩
end GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.CuspMeanBound
