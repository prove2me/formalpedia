-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.sa_p_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:36.789141+00:00
-- url     : https://prove2.me/submissions/f230ab5b-e2d1-4f75-a2d5-b8d2e9fa192f

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_50.hex_cd.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_sa_it_add
import Theorems.hex_dc.hex_4d.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_it_C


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
    (B : Base O) (hd : ϖ ∣ (B.ℓ : O)) (hE3 : ∀ s, B.E3it s) (s : ℕ) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) (B.p s) ≠ 0 := by
  have : IsDomain (O ⧸ Ideal.span {ϖ}) := Ideal.Quotient.isDomain _
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    obtain ⟨u, hu⟩ := hE3 s
    have hl : Ideal.Quotient.mk (Ideal.span {ϖ}) (B.ℓ : O) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
    have hp : B.p s = (u : PowerSeries O) * X * ∏ k ∈ Finset.range s, B.p k ^ (B.ℓ - 1)
        + C (B.ℓ : O) := by
      rw [Base.p, Base.q, sa_it_add, IdempotentNormalFormsRhoFacts.it_C, hu]
    rw [hp, map_add, PowerSeries.map_C, hl, map_zero, add_zero, map_mul, map_mul, map_prod,
      PowerSeries.map_X]
    refine mul_ne_zero (mul_ne_zero ?_ X_ne_zero) ?_
    · exact (u.isUnit.map (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})))).ne_zero
    · refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
      rw [map_pow]
      exact pow_ne_zero _ (ih k (Finset.mem_range.mp hk))
end Formalism.ExponentWindows.E.GoodPlacesAlt
