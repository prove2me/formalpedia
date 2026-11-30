-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA.ktype_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:56:12.187788+00:00
-- url     : https://prove2.me/submissions/0d90ce4f-3ea2-470e-b3d5-61081db76afe

import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_52.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndepA
import Theorems.hex_35.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_isKStable_biTranslate_of_isKStable
import Theorems.hex_3d.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_isKStable_of_isKStable_biTranslate
import Theorems.hex_a1.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_wt12
import Theorems.hex_a5.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_wt21
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_ne_a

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
include hrep hab hba ha hb
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
theorem _root_.solution (μ : Fin n → ℝ) (S : Submodule ℂ H) :
    Formalism.MainNotions.S.IsKTypeOf ε (fun g => σ₁ (b * g * a)) μ S ↔ Formalism.MainNotions.S.IsKTypeOf ε σ₁ μ S := by
  have hst : ∀ T : Submodule ℂ H, Formalism.MainNotions.S.IsKStableOn ε (fun g => σ₁ (b * g * a)) T ↔
      Formalism.MainNotions.S.IsKStableOn ε σ₁ T :=
    fun T => ⟨isKStable_of_isKStable_biTranslate σ₁ hba ha hb, isKStable_biTranslate_of_isKStable σ₁ ha hb⟩
  constructor
  · rintro ⟨hfd, hs, hmin, ⟨v, hvS, hv0, hwt⟩, hdom⟩
    have hs' := (hst S).1 hs
    refine ⟨hfd, hs', fun S' hS' hst' => hmin S' hS' ((hst S').2 hst'),
      ⟨σ₁ a v, hs' a ha v hvS, ne_a σ₁ hrep ha hv0, wt21 σ₁ hrep hab ha hb hwt⟩, ?_⟩
    intro μ' u huS hu0 hwu
    exact hdom μ' (σ₁ b u) (hs' b hb u huS) (ne_a σ₁ hrep hb hu0) (wt12 σ₁ hrep hab ha hb hwu)
  · rintro ⟨hfd, hs, hmin, ⟨v, hvS, hv0, hwt⟩, hdom⟩
    refine ⟨hfd, (hst S).2 hs, fun S' hS' hst' => hmin S' hS' ((hst S').1 hst'),
      ⟨σ₁ b v, hs b hb v hvS, ne_a σ₁ hrep hb hv0, wt12 σ₁ hrep hab ha hb hwt⟩, ?_⟩
    intro μ' u huS hu0 hwu
    exact hdom μ' (σ₁ a u) (hs a ha u huS) (ne_a σ₁ hrep ha hu0) (wt21 σ₁ hrep hab ha hb hwu)
end ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
