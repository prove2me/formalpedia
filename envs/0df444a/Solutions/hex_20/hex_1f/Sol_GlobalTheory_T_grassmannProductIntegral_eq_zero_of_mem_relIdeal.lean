-- Prove2me | solution 1 for GlobalTheory.T.grassmannProductIntegral_eq_zero_of_mem_relIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:53:11.956306+00:00
-- url     : https://prove2.me/submissions/d5cfe6ab-2b64-4683-8ce9-2d93224a2e23

import Mathlib
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqZeroOfMemRelIdeal
import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_f7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqZeroOfMemRelIdealStatement
import Theorems.hex_20.hex_68.Thm_GlobalTheory_GrassTop_intGr_eq_zero_of_mem_relIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Q : MvPolynomial ((E →+* ℂ) × ℕ) ℝ), Q ∈ relIdeal H Dw → intGr H Dw Q = 0 := by
  first | exact @GlobalTheory.GrassTop.intGr_eq_zero_of_mem_relIdeal | exact GlobalTheory.GrassTop.intGr_eq_zero_of_mem_relIdeal | (intros; apply GlobalTheory.GrassTop.intGr_eq_zero_of_mem_relIdeal <;> assumption)
end _root_.GlobalTheory.T
