-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA.isKStable_of_isKStable_biTranslate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:41:59.098163+00:00
-- url     : https://prove2.me/submissions/6b995870-d584-4260-83c8-595b6f46a895

import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_52.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndepA
import Theorems.hex_e7.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_kset_mul
import Theorems.hex_41.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_conj_back

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (σ₁ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) {a b : Matrix (Fin n) (Fin n) ℂ}
  (hrep : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ₁)
  (hab : a * b = 1) (hba : b * a = 1) (ha : a ∈ Formalism.REAL.Kset ε) (hb : b ∈ Formalism.REAL.Kset ε)
include hba ha hb
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
theorem _root_.solution {S : Submodule ℂ H} (h : Formalism.MainNotions.S.IsKStableOn ε (fun g => σ₁ (b * g * a)) S) :
    Formalism.MainNotions.S.IsKStableOn ε σ₁ S := by
  intro g hg v hv
  have h1 : σ₁ (b * (a * g * b) * a) v ∈ S := h (a * g * b) (kset_mul (kset_mul ha hg) hb) v hv
  rwa [conj_back hba] at h1
end ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
