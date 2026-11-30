-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PolynomialValuationLemmas.card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:27:41.867218+00:00
-- url     : https://prove2.me/submissions/c5119e88-f1ca-4614-98ed-76061120827b

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Theorems.hex_6f.hex_a0.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_sum_le_sum_cover
import Theorems.hex_4d.hex_6b.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_cover
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PolynomialValuationLemmas
namespace Formalism.ExponentWindows.E.PolynomialValuationLemmas
theorem _root_.solution {JS : Finset ℤ} {K : ℕ} {a : Fin K → ℤ} {y : Fin K → ℕ} {R : ℕ}
    (h : InWindows JS K a y R) : (JS.erase 0).card ≤ ∑ k, y k := by
  calc (JS.erase 0).card = ∑ i ∈ JS.erase 0, 1 := by simp
    _ ≤ ∑ k, ∑ i ∈ (JS.erase 0).filter (fun i => i ∈ Finset.Ico (a k) (a k + (y k : ℤ))), 1 :=
        sum_le_sum_cover (fun k => Finset.Ico (a k) (a k + (y k : ℤ))) _ (cover h) (fun _ => 1)
    _ ≤ ∑ k, y k := Finset.sum_le_sum fun k _ => by
        rw [← Finset.card_eq_sum_ones]
        calc _ ≤ (Finset.Ico (a k) (a k + (y k : ℤ))).card :=
              Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = y k := by simp
end Formalism.ExponentWindows.E.PolynomialValuationLemmas
