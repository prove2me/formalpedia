-- Prove2me | Definitions.hex_32.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummable
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:25.039573+00:00
-- url     : https://prove2.me/theorems/327ba52c-8350-5790-81cc-96d55f8583ea
-- title:
--   Theta Series Summable
-- statement:
--   Definitions and structural lemmas for Theta Series Summable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaSeriesSummable.lean

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SummableGaussianCoset
import Definitions.hex_e6.hex_ea.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_LatSumPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.ThetaSum
section Global
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
def mulOh (N : ℕ) : Set (A F) := {x | ∃ y ∈ Oh F, x = (N : A F) * y}
def vecN (gf : Matrix ι ι (A F)) (N : ℕ) : Set (ι → A F) := {y | ∀ i, (gf⁻¹ *ᵥ y) i ∈ mulOh (F := F) N}
def indN (gf : Matrix ι ι (A F)) (N : ℕ) : (ι → A F) → ℂ := Set.indicator (vecN gf N) fun _ => 1
end Global
end GlobalTheory.CompanionTheory.SW.ThetaSum


