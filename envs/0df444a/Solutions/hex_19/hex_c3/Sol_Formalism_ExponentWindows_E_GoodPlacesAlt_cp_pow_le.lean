-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.cp_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:11:28.382034+00:00
-- url     : https://prove2.me/submissions/60552061-2de0-4189-a94a-69d5163eeaaa

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_be.hex_c6.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_C_mul
import Theorems.hex_58.hex_c9.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_X_mul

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
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (l : O) (m : ℕ) :
    (Ideal.span {C l, X} : Ideal (PowerSeries O)) ^ m ≤ cpI l m := by
  induction m with
  | zero => intro f _ k hk; omega
  | succ m ih =>
    rw [pow_succ']
    refine Ideal.mul_le.2 fun a ha s hs => ?_
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 ha
    have : (c * C l + d * X) * s = c * (C l * s) + d * (X * s) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (cp_C_mul (ih hs)))
      (Ideal.mul_mem_left _ _ (cp_X_mul (ih hs)))
end Formalism.ExponentWindows.E.GoodPlacesAlt
