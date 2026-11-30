-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellSec_shift_44b6e9ad1b60
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:55:14.259655+00:00
-- url     : https://prove2.me/submissions/b61e742b-7128-4da6-9a41-b638a548e321

import Mathlib
import Definitions.hex_bb.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideBis
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
import Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
import Definitions.hex_04.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalNeZeroOfMemCellMon
import Theorems.hex_9b.hex_55.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_mul__173b2eaedcda
import Theorems.hex_45.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_X_pow_c9cf4ac838ee
import Theorems.hex_a2.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_unique_75ff9b2cab59
import Theorems.hex_67.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellMon_split_573d3cfa5cf3
import Theorems.hex_e1.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellMon_isMultiHomog_4d2f2aed8d19
import Theorems.hex_38.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_aeval_ne_zero_of_mem_cellMon_d7c9d78d5840
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver chartRingOver cellMon)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
variable {S : Type} [CommRing S] {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
theorem _root_.solution [DecidableEq K] (y : (Σ k, ι k) → Ω) (γ : K → ℤ) {B B' : ∀ k, Finset (ι k)} {k : K} {i : ι k}
    (hy : y ⟨k, i⟩ ≠ 0) (hB : CellMeets y B) (hB' : ∀ k' (i' : ι k'), i' ∈ B' k' → (⟨k', i'⟩ : Σ k, ι k) = ⟨k, i⟩ ∨ i' ∈ B k')
    {z : Ω} (hz : z ∈ cellSec S y γ B') :
    ∃ r : ℕ, ∀ r' : ℕ, r ≤ r' → y ⟨k, i⟩ ^ r' * z ∈ cellSec S y (γ + Pi.single k (r' : ℤ)) B := by
  unfold cellSec at hz
  split_ifs at hz with hB'm
  swap
  · rw [Submodule.mem_bot] at hz
    exact ⟨0, fun r' _ => by rw [hz, mul_zero]; exact Submodule.zero_mem _⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g, t, a, ht, hta, hγ, hg, rfl⟩ := hz
    have ht0 := aeval_ne_zero_of_mem_cellMon hB'm ht
    obtain ⟨s, t', ht', rfl⟩ := cellMon_split hB' ht
    obtain ⟨a', ha'⟩ := cellMon_isMultiHomog ht'
    have hne : X ⟨k, i⟩ ^ s * t' ≠ 0 := fun h => ht0 (by rw [h, map_zero])
    have haa := isMultiHomog_unique hta (isMultiHomog_mul' (isMultiHomog_X_pow k i s) ha') hne
    have ht'0 := aeval_ne_zero_of_mem_cellMon hB ht'
    refine ⟨s, fun r' hr' => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, r' = s + d := ⟨r' - s, by omega⟩
    unfold cellSec
    rw [if_pos hB]
    refine Submodule.subset_span ⟨X ⟨k, i⟩ ^ d * g, t', a', ht', ha', fun k' => ?_, ?_, ?_⟩
    · have h1 := hγ k'
      have h2 := congrFun haa k'
      simp only [Pi.add_apply] at h2 ⊢
      by_cases hk : k' = k
      · subst hk
        simp only [Pi.single_eq_same] at h2 ⊢
        omega
      · simp only [Pi.single_eq_of_ne hk] at h2 ⊢
        omega
    · convert isMultiHomog_mul' (isMultiHomog_X_pow k i d) hg using 1
      funext k'
      have h1 := hγ k'
      have h2 := congrFun haa k'
      simp only [Pi.add_apply] at h2 ⊢
      by_cases hk : k' = k
      · subst hk
        simp only [Pi.single_eq_same] at h2 ⊢
        omega
      · simp only [Pi.single_eq_of_ne hk] at h2 ⊢
        omega
    · simp only [map_mul, map_pow, aeval_X]
      field_simp
      ring
  | zero => exact ⟨0, fun r' _ => by rw [mul_zero]; exact Submodule.zero_mem _⟩
  | add u v _ _ hu hv =>
    obtain ⟨r₁, h₁⟩ := hu
    obtain ⟨r₂, h₂⟩ := hv
    exact ⟨max r₁ r₂, fun r' hr' => by
      rw [mul_add]
      exact Submodule.add_mem _ (h₁ r' (le_of_max_le_left hr')) (h₂ r' (le_of_max_le_right hr'))⟩
  | smul c u _ hu =>
    obtain ⟨r, h⟩ := hu
    exact ⟨r, fun r' hr' => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c (h r' hr')⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
