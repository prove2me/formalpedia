-- Prove2me | solution 1 for GlobalTheory.LatDom.exists_cone_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:19:47.598533+00:00
-- url     : https://prove2.me/submissions/05c82694-0fc5-4b28-8fdc-e8e0dfa65835

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_d4.hex_b1.Thm_GlobalTheory_LatDom_measurable_mul_left
import Theorems.hex_67.hex_9e.Thm_GlobalTheory_LatDom_lintegral_haarGL_mul_left
import Theorems.hex_0d.hex_f9.Thm_GlobalTheory_LatDom_detNorm_emb_pos
import Theorems.hex_59.hex_d7.Thm_GlobalTheory_LatDom_detNorm_emb_mul_pos
import Theorems.hex_66.hex_52.Thm_GlobalTheory_LatDom_mem_autGL
import Theorems.hex_61.hex_72.Thm_GlobalTheory_LatDom_measurableSet_pos
import Theorems.hex_13.hex_95.Thm_GlobalTheory_LatDom_measurableSet_dom
import Theorems.hex_f2.hex_7c.Thm_GlobalTheory_LatDom_exists_mul_mem_dom
import Theorems.hex_09.hex_cf.Thm_GlobalTheory_LatDom_scl_mem_dom
import Theorems.hex_ec.hex_3a.Thm_GlobalTheory_LatDom_covol_eq
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E → ∀ j : ℕ, ∀ Λ : Submodule (𝓞 E) (Fin j → E), Submodule.IsLattice E Λ → ∃ D : Set (MatInf E j), MeasurableSet D ∧ D ⊆ {g | 0 < detNorm E j g} ∧ (∀ g, 0 < detNorm E j g → ∃ γ ∈ autGL E j Λ, γ * g ∈ D) ∧ (∀ g ∈ D, ∀ t : ℝ, 0 < t → (fun w a b => (t : ℂ) * g w a b) ∈ D) ∧ ∀ (G : MatInf E j → ENNReal) (A : Set (MatInf E j)), Measurable (fun g => {g | 0 < detNorm E j g}.indicator G g) → (∀ γ ∈ autGL E j Λ, ∀ g, 0 < detNorm E j g → G (γ * g) = G g) → MeasurableSet A → A ⊆ {g | 0 < detNorm E j g} → (∀ γ ∈ autGL E j Λ, ∀ g ∈ A, γ * g ∈ A) → covol (autGL E j Λ) (((haarGL E j).restrict {g | 0 < detNorm E j g}).withDensity G) A = ∫⁻ g in A ∩ D, G g ∂(haarGL E j) := by
  intro E _ _ _ j Λ hΛ
  refine ⟨dom Λ, measurableSet_dom Λ, fun x hx => hx.1, ?_, fun g hg t ht => scl_mem_dom hg ht, ?_⟩
  · intro g hg
    obtain ⟨γ, hγ, h⟩ := exists_mul_mem_dom Λ hΛ g hg
    exact ⟨emb γ, mem_autGL.2 ⟨γ, hγ, rfl⟩, h⟩
  intro G A hG hGinv hA hAX hinv
  have hAD := hA.inter (measurableSet_dom Λ)
  rw [covol_eq Λ hΛ _ ?_ ?_ A hA hAX hinv]
  · rw [withDensity_apply _ hAD, Measure.restrict_restrict hAD,
      Set.inter_eq_left.2 (Set.inter_subset_left.trans hAX)]
  · intro γ hγ
    rw [← withDensity_indicator measurableSet_pos]
    set G' : MatInf E j → ENNReal := {g | 0 < detNorm E j g}.indicator G with hG'
    have hG1 : Measurable G' := hG
    have hG2 : ∀ x, G' (emb γ * x) = G' x := by
      intro x
      by_cases hx : 0 < detNorm E j x
      · rw [hG', Set.indicator_of_mem (show x ∈ {g | 0 < detNorm E j g} from hx),
          Set.indicator_of_mem (show emb γ * x ∈ {g | 0 < detNorm E j g} from (detNorm_emb_mul_pos γ x).2 hx)]
        exact hGinv _ (mem_autGL.2 ⟨γ, hγ, rfl⟩) x hx
      · rw [hG', Set.indicator_of_notMem (show x ∉ {g | 0 < detNorm E j g} from hx),
          Set.indicator_of_notMem
            (show emb γ * x ∉ {g | 0 < detNorm E j g} from fun h => hx ((detNorm_emb_mul_pos γ x).1 h))]
    ext s hs
    have hm := measurable_mul_left (emb γ)
    rw [Measure.map_apply hm hs, withDensity_apply _ hs, withDensity_apply _ (hm hs), ← lintegral_indicator hs,
      ← lintegral_indicator (hm hs), ← lintegral_haarGL_mul_left (emb γ) (detNorm_emb_pos γ) _ (hG1.indicator hs)]
    refine lintegral_congr fun x => ?_
    by_cases hx : emb γ * x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ (fun x => emb γ * x) ⁻¹' s from hx), hG2]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ (fun x => emb γ * x) ⁻¹' s from hx)]
  · refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_pos.compl, Set.compl_inter_self, measure_empty]
end GlobalTheory.LatDom
