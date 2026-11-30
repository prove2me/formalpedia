-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.dsUniv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:58:05.402332+00:00
-- url     : https://prove2.me/submissions/14f7e262-dee6-46d8-86db-c46ae628fd37

import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_ae.hex_43.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_DSUniv
import Theorems.hex_b3.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_dsu_kset_subset
import Theorems.hex_a0.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_dsu_lowKSub_map
import Theorems.hex_30.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_isDS_props_of_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (n : ℕ) : DSUnivStatement n := by
  intro ε lam hlam h hgap H₁ _ _ _ σ₁ H₂ _ _ _ σ₂ hDS₁ hDS₂ w₁ hw₁
  have hh : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h := by
    have h1 : 2 + max (3 * (n : ℝ) / 2) (1 + (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ)) ≤ hNeed ε :=
      le_max_left _ _
    have h2 := le_max_right (3 * (n : ℝ) / 2) (1 + (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ))
    linarith [hgap.2.2]
  obtain ⟨U, hU⟩ := (isDS_props_of_gap n ε lam hlam h hgap.2.1 hh H₁ σ₁ hDS₁).2.2.2.2 H₂ σ₂ hDS₂
  have hUK : ∀ g ∈ Formalism.REAL.Kset ε, ∀ x, U (σ₁ g x) = σ₂ g (U x) :=
    fun g hg x => hU g (dsu_kset_subset ε hg) x
  refine ⟨U w₁, ⟨by rw [LinearIsometryEquiv.norm_map]; exact hw₁.1, dsu_lowKSub_map U hUK lam hw₁.2⟩, ?_⟩
  intro g hg
  rw [← hU g hg, LinearIsometryEquiv.inner_map_map]
end ReciprocityTheory.ChartRestriction.DS.Lap
