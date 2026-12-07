-- Prove2me | solution 1 for GlobalTheory.T.coeff_frobeniusDoublePowerSeries_congr_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:30:38.076016+00:00
-- url     : https://prove2.me/submissions/f6ac7a61-f9b5-4b00-b84a-8280f8fbb3f9

import Mathlib
import Definitions.hex_4b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffFrobeniusDoublePowerSeriesCongrBox
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_ad.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffFrobeniusDoublePowerSeriesCongrBoxStatement
import Theorems.hex_76.hex_c0.Thm_GlobalTheory_CrysPrism_coeff_frob2_congr_box
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : Type) [NormedField K] (φ₂ : K⟦X⟧⟦X⟧ →+* K⟦X⟧⟦X⟧), (∀ f : K⟦X⟧, φ₂ (C f) = C (frob K l f)) → φ₂ X = (C X + X) ^ l - C (X ^ l) → ∀ (i n : ℕ) (G H : K⟦X⟧⟦X⟧), (∀ i' ≤ i, ∀ n' ≤ n, coeff n' (coeff i' G) = coeff n' (coeff i' H)) → coeff n (coeff i (φ₂ G)) = coeff n (coeff i (φ₂ H)) := by
  first | exact @GlobalTheory.CrysPrism.coeff_frob2_congr_box | exact GlobalTheory.CrysPrism.coeff_frob2_congr_box | (intros; apply GlobalTheory.CrysPrism.coeff_frob2_congr_box <;> assumption)
end _root_.GlobalTheory.T
