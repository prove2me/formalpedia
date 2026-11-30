-- Prove2me | solution 1 for GlobalTheory.IntegralJets.mem_span_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:14:49.350091+00:00
-- url     : https://prove2.me/submissions/5e0d369c-0f83-4c56-b6a5-e321d56b2ef5

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_12.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_AlgChart
import Definitions.hex_80.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LocalResidues
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Theorems.hex_1b.hex_6a.Thm_GlobalTheory_IntegralJets_pow_mono
import Theorems.hex_7b.hex_5e.Thm_GlobalTheory_IntegralJets_pow_le_of_aug
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_b3.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_H1_JetApproximation_pow_mono
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.H1.SquareUnits
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IntegralJets
variable {F R : Type} [CommRing F] [CommRing R] [Algebra F R]
namespace GlobalTheory.IntegralJets
theorem _root_.solution {s : Set R} (h1 : (1 : R) ∈ s) (hs : Algebra.adjoin F s = ⊤) (aug : R →ₐ[F] F) (D : ℕ)
    (hD : RingHom.ker aug ^ (D + 1) = ⊥) (a : R) : a ∈ Submodule.span F s ^ D := by
  have h1' : 1 ≤ Submodule.span F s := Submodule.one_le.2 (Submodule.subset_span h1)
  have ha : a ∈ Algebra.adjoin F s := hs ▸ trivial
  suffices h : ∃ n, a ∈ Submodule.span F s ^ n by
    obtain ⟨n, hn⟩ := h
    exact pow_le_of_aug h1' aug D hD n hn
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by rw [pow_one]; exact Submodule.subset_span hx⟩
  | algebraMap c => exact ⟨0, by rw [pow_zero]; exact Submodule.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨n₁, h₁⟩ := hx
    obtain ⟨n₂, h₂⟩ := hy
    exact ⟨max n₁ n₂, add_mem (pow_mono h1' (le_max_left _ _) h₁) (pow_mono h1' (le_max_right _ _) h₂)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n₁, h₁⟩ := hx
    obtain ⟨n₂, h₂⟩ := hy
    exact ⟨n₁ + n₂, by rw [pow_add]; exact Submodule.mul_mem_mul h₁ h₂⟩
end GlobalTheory.IntegralJets
