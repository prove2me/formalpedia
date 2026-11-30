-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.cp_mem_pow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:29.586345+00:00
-- url     : https://prove2.me/submissions/56e28db4-4440-4d33-a193-f51ecc66d91b

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_19.hex_c3.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_pow_le
import Theorems.hex_a7.hex_36.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_le_pow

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
theorem _root_.solution (l : O) (m : ℕ) (f : PowerSeries O) :
    f ∈ (Ideal.span {C l, X} : Ideal (PowerSeries O)) ^ m ↔
      ∀ k, k < m → l ^ (m - k) ∣ coeff k f :=
  ⟨fun h => cp_pow_le l m h, fun h => cp_le_pow l m h⟩
end Formalism.ExponentWindows.E.GoodPlacesAlt
