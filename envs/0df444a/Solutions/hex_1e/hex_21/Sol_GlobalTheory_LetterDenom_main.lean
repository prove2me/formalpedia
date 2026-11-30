-- Prove2me | solution 1 for GlobalTheory.LetterDenom.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:01:31.300408+00:00
-- url     : https://prove2.me/submissions/78f1a73f-8061-4299-bed6-c9cea44a0dd7

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Theorems.hex_48.hex_e4.Thm_GlobalTheory_LetterDenom_isDomain_letter
import Theorems.hex_20.hex_9b.Thm_GlobalTheory_LetterDenom_algebraMap_letter_injective
import Theorems.hex_6e.hex_b8.Thm_GlobalTheory_LetterDenom_exists_lift
import Theorems.hex_cb.hex_a4.Thm_GlobalTheory_LetterDenom_denominators
import Theorems.hex_9d.hex_c5.Thm_GlobalTheory_LetterDenom_comp_eq_of_letters
import Theorems.hex_29.hex_83.Thm_GlobalTheory_LetterDenom_flat_letter
import Theorems.hex_85.hex_f3.Thm_GlobalTheory_LetterDenom_toLaurent_injective
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterDenom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.LetterDenom
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Tv : CDVR) (ϖ : Tv.V), ϖ ≠ 0 → IsDomain (ArcSR Dw Tv.V ϖ) ∧ Function.Injective (algebraMap (MvPolynomial (ArcLt Dw) (PowerSeries Tv.V)) (ArcSR Dw Tv.V ϖ)) ∧ ((arcιR Dw Tv.V ϖ).comp (PowerSeries.C (R := Tv.V))).Flat ∧ (∃ ψ : ArcSR Dw Tv.V ϖ →+* ArcS Dw Tv.Fr, ψ.comp (arcιR Dw Tv.V ϖ) = (arcι Dw Tv.Fr).comp (PowerSeries.map (algebraMap Tv.V Tv.Fr)) ∧ ∀ x : ArcLt Dw, ψ (arcXR Dw Tv.V ϖ x) = arcX Dw Tv.Fr x.1 x.2.1 x.2.2) ∧ ∀ ψ : ArcSR Dw Tv.V ϖ →+* ArcS Dw Tv.Fr, ψ.comp (arcιR Dw Tv.V ϖ) = (arcι Dw Tv.Fr).comp (PowerSeries.map (algebraMap Tv.V Tv.Fr)) → (∀ x : ArcLt Dw, ψ (arcXR Dw Tv.V ϖ x) = arcX Dw Tv.Fr x.1 x.2.1 x.2.2) → ∀ f : ArcSR Dw Tv.V ϖ, (∃ P : MvPolynomial (ArcLt Dw) (LaurentSeries Tv.Fr), algebraMap _ (ArcS Dw Tv.Fr) P = ψ f) → ∃ (N : ℕ) (G : MvPolynomial (ArcLt Dw) (PowerSeries Tv.V)), f * arcιR Dw Tv.V ϖ (PowerSeries.C (R := Tv.V) ϖ * PowerSeries.X) ^ N = algebraMap _ (ArcSR Dw Tv.V ϖ) G := by
  intro E _ _ _ H Dw Tv ϖ hϖ
  have hφ := toLaurent_injective Tv.V Tv.Fr (algebraMap Tv.V Tv.Fr) (IsFractionRing.injective Tv.V Tv.Fr)
  refine ⟨isDomain_letter Dw Tv.V hϖ, algebraMap_letter_injective Dw Tv.V hϖ, flat_letter Dw Tv.V hϖ, ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := exists_lift Dw Tv.V Tv.Fr hϖ _ hφ
    exact ⟨ψ, (comp_eq_of_letters Dw Tv.V Tv.Fr _ ψ).1 hψ⟩
  · rintro ψ h1 h2 f ⟨P, hP⟩
    exact denominators Dw Tv.V Tv.Fr hϖ _ hφ ψ ((comp_eq_of_letters Dw Tv.V Tv.Fr _ ψ).2 ⟨h1, h2⟩) f P hP
end GlobalTheory.LetterDenom
