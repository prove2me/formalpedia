-- Prove2me | solution 1 for RootFieldNumerics.Ii.additive_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:45:29.714142+00:00
-- url     : https://prove2.me/submissions/8b5a48b8-41e6-43c2-9cb0-723910fe281c

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_50.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_CombLineSmoothConjInvariant
import Definitions.hex_f1.hex_4e.Def_Development_WeilBound_CoreStatements_FlagImmersions_IntersectionMultilinearOneSlot
import Theorems.hex_64.hex_d6.Thm_RootFieldNumerics_Ii_indLine_smooth
import Theorems.hex_00.hex_18.Thm_RootFieldNumerics_Ii_tensor_indLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics
open RootFieldNumerics.Ii
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace RootFieldNumerics.Ii
theorem _root_.solution (φ : HermLine ι → ℝ)
    (hφ : ∀ A B, IsSmoothHerm A → IsSmoothHerm B → φ (A.tensor B) = φ A + φ B)
    {A B : HermLine ι} (hA : IsSmoothHerm A) (hB : IsSmoothHerm B) (ha : A.a = B.a)
    (hh : ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → A.h z = B.h z) : φ A = φ B := by
  have h1 := hφ A _ hA indLine_smooth
  have h2 := hφ B _ hB indLine_smooth
  rw [tensor_indLine ha hh] at h1
  linarith
end RootFieldNumerics.Ii
