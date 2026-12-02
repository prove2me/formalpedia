-- Prove2me | Definitions.hex_e3.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumIntegralBound
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumIntegralBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:21:05.449475+00:00
-- url     : https://prove2.me/theorems/e324f9b9-5075-5f98-84ff-0e5a33289530
-- title:
--   First Minimum Integral Bound
-- statement:
--   Definitions and structural lemmas for First Minimum Integral Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FirstMinimumIntegralBound.lean

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_26.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAttainedWithBoundsStatement
import Definitions.hex_ae.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumContinuousCuspWeightMeasurableStatement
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
namespace GlobalTheory.CompanionTheory.Ar.Cusp
open GroundTheory.Automorphic
section Card
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end Card
section Count
end Count
section Group
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
  [Module (𝓞 E) Λ] {Ψ : Type} [Fintype Ψ] {j j' n : ℕ} {F : UnivFam E Ψ j j' n g Λ}
def GroupDict.shortSet (Δ : GroupDict F) (C : ℕ) : Set (Fin (j + j') → E) :=
  {x | x ∈ Δ.e.range ∧ x ≠ 0 ∧ Δ.h.toSesq x x = 0 ∧ lineIndex E Δ.e.range x ≤ C}
end Group
section Main
end Main
end GlobalTheory.CompanionTheory.Ar.Cusp


