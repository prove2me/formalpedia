-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.sa_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:44:13.170747+00:00
-- url     : https://prove2.me/submissions/c16fd0c9-3610-4e31-84e0-8ddffaa14cfc

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_db.hex_86.Thm_Formalism_ExponentWindows_C_dvd_of_C_dvd_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] (ϖ : O) [(Ideal.span {ϖ}).IsMaximal]
    (hϖ0 : ϖ ≠ 0) (f : PowerSeries O)
    (hf : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) f ≠ 0) (N : ℕ) :
    ∀ z : PowerSeries O, C (ϖ ^ N) * z ∈ Ideal.span {f} → z ∈ Ideal.span {f} := by
  have hC0 : (C ϖ : PowerSeries O) ≠ 0 := by
    intro h0
    have := congrArg (coeff 0) h0
    rw [coeff_C, if_pos rfl, map_zero] at this
    exact hϖ0 this
  induction N with
  | zero => intro z hz; simpa using hz
  | succ N ih =>
    intro z hz
    apply ih
    rw [Ideal.mem_span_singleton] at hz ⊢
    obtain ⟨w, hw⟩ := hz
    have hdvd : C ϖ ∣ f * w := ⟨C (ϖ ^ N) * z, by rw [← hw, pow_succ, map_mul]; ring⟩
    obtain ⟨w', rfl⟩ := Formalism.ExponentWindows.C_dvd_of_C_dvd_mul ϖ f w hf hdvd
    refine ⟨w', ?_⟩
    apply mul_left_cancel₀ hC0
    rw [pow_succ, map_mul] at hw
    linear_combination hw
end Formalism.ExponentWindows.E.GoodPlacesAlt
