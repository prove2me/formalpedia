-- Prove2me | solution 1 for Formalism.ExponentWindows.E.one_add_unit_pow_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:45:04.387407+00:00
-- url     : https://prove2.me/submissions/c2c6b4ae-d3ba-44a7-bd71-98e944c94aaa

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_a5.hex_d0.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_one_add_pow_sub_one_valuation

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
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
namespace Formalism.ExponentWindows.E
theorem _root_.solution : ExistsGammaXUnitShape := by
  intro O _ _ _ ϖ B hϖ hd hp h3 h4
  obtain ⟨e, he⟩ := h4
  have hl : ¬IsUnit (B.ℓ : O) := not_isUnit_of_not_isUnit_dvd hϖ.not_isUnit hd
  have he0 : IsUnit (constantCoeff (e : PowerSeries O)) := e.isUnit.map constantCoeff
  refine ⟨1 + (B.ℓ : O) * constantCoeff (e : PowerSeries O), ?_, one_add_pow_sub_one_valuation hp h3 hl he0⟩
  have hX : (X : PowerSeries O) ∣ (e : PowerSeries O) - C (constantCoeff (e : PowerSeries O)) := by
    rw [X_dvd_iff]
    simp
  obtain ⟨e', he'⟩ := hX
  refine ⟨C (constantCoeff (e : PowerSeries O)) + e' * X + e' * C (B.ℓ : O), ?_⟩
  have h5 : (e : PowerSeries O) = C (constantCoeff (e : PowerSeries O)) + X * e' := by
    rw [← he']
    ring
  rw [he]
  conv_lhs => rw [h5]
  simp only [Base.q, map_add, map_mul, map_one, map_natCast]
  ring
end Formalism.ExponentWindows.E
