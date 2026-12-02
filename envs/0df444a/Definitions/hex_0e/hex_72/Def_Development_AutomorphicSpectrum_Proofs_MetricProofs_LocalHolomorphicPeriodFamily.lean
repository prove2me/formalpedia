-- Prove2me | Definitions.hex_0e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicPeriodFamily
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicPeriodFamily
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T17:26:38.977808+00:00
-- url     : https://prove2.me/theorems/0e72ed9c-c901-5203-8b6f-368969e51724
-- title:
--   Local Holomorphic Period Family
-- statement:
--   Definitions and structural lemmas for Local Holomorphic Period Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicPeriodFamily.lean

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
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
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem
section Lattice
variable {g : ℕ} {Λ : Type} [AddCommGroup Λ]
end Lattice
section Diff
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
end Diff
section Frames
variable {g : ℕ} {Λ : Type} [AddCommGroup Λ]
end Frames
section Eigen
variable {E : Type} [Field E] [NumberField E] {g : ℕ}
end Eigen
section Family
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g n : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
end Family
end GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem
namespace GlobalTheory.CompanionTheory.Ar.Cusp
open PeriodOfRiem
end GlobalTheory.CompanionTheory.Ar.Cusp


