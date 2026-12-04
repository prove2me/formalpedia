-- Prove2me | Definitions.hex_d7.hex_fa.Def_Development_WeilBound_CoreStatements_FlagImmersions_ValNeOfIntegral
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_ValNeOfIntegral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:17:03.918146+00:00
-- url     : https://prove2.me/theorems/d7fa0ebd-056a-5ec3-a243-42b40a9d29a7
-- title:
--   Val Ne Of Integral
-- statement:
--   Definitions and structural lemmas for Val Ne Of Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ValNeOfIntegral.lean

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Definitions.hex_a4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionPotentialPullback
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_47.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHermLineOfLocalSmooth
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FubiniStudyMetricSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
namespace Flat
open GlobalTheory.CompanionTheory.Ar.LocVal
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
def Rep (y : (Σ k, ι k) → Ω) (a : K → ℤ) (ks : K) (d : ι ks × MRing ι × MRing ι) : Prop :=
  ∃ dg dh : K → ℕ, IsMultiHomog d.2.1 dg ∧ IsMultiHomog d.2.2 dh ∧ (∀ k, (dg k : ℤ) = dh k + a k) ∧
    aeval y d.2.1 = y ⟨ks, d.1⟩ * aeval y d.2.2
def NZ {ks : K} (d : ι ks × MRing ι × MRing ι) (z : (Σ k, ι k) → ℂ) : Prop :=
  z ⟨ks, d.1⟩ ≠ 0 ∧ aeval z d.2.1 ≠ 0 ∧ aeval z d.2.2 ≠ 0
def rho {ks : K} (d : ι ks × MRing ι × MRing ι) (z : (Σ k, ι k) → ℂ) : ℂ :=
  z ⟨ks, d.1⟩ * aeval z d.2.2 / aeval z d.2.1
end Flat
end RootFieldNumerics.Ref


