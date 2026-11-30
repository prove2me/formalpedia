-- Prove2me | solution 1 for GlobalTheory.T.different_ideal_local_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:25:22.142622+00:00
-- url     : https://prove2.me/submissions/c2374c35-6963-45db-a3b3-9b0b3b65c2b6

import Mathlib
import Definitions.hex_24.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentIdealLocalGenerator
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_a9.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentIdealLocalGeneratorStatement
import Theorems.hex_51.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_differentIdeal_principal_in_localSubring


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Ω : Type) [Field Ω] [CharZero Ω] (R : Subring Ω) [IsLocalRing R] (σ : 𝓞 F →+* Ω), (∀ a, σ a ∈ R) → ∃ d₀ ∈ differentIdeal ℤ (𝓞 F), σ d₀ ≠ 0 ∧ ∀ d ∈ differentIdeal ℤ (𝓞 F), σ d / σ d₀ ∈ R := by
  first | exact @GlobalTheory.CompanionTheory.Ar.differentIdeal_principal_in_localSubring | exact GlobalTheory.CompanionTheory.Ar.differentIdeal_principal_in_localSubring | (intros; apply GlobalTheory.CompanionTheory.Ar.differentIdeal_principal_in_localSubring <;> assumption)
end _root_.GlobalTheory.T
