-- Prove2me | solution 1 for P2M_PositivityTheory_Xgp_W_dual_sum__b45ce5b74714
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:00:45.22898+00:00
-- url     : https://prove2.me/submissions/0de12c57-15ff-4266-b7da-552eea06cd54

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_bb.hex_e3.Thm_PositivityTheory_Xgp_W_dual_sum
import Theorems.hex_71.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
namespace PositivityTheory.Xgp.W
theorem _root_.solution {R : Type} [CommRing R] {κ : Type} [Fintype κ] (i : Fin N) (u : κ → Finset (Fin N) → R)
    (u' : Finset (Fin N) → κ → R)
    (hu : ∀ I I', IsStepRows N j i I → IsStepRows N j i I' → ∑ m, u' I m * u m I' = if I = I' then 1 else 0)
    (H H' : Matrix (Fin N) (Fin N) R) (J J' : Finset (Fin N))
    (hw : ∀ I, ¬ IsStepRows N j i I → minorIJ H I J = 0) :
    ∑ m, (∑ I, (if IsStepRows N j i I then minorIJ H' J' I else 0) * u' I m) * ∑ I', u m I' * minorIJ H I' J =
      minorIJ (H' * H) J' J := by
  rw [minorIJ_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs with hI
  · simp only [mul_assoc]
    rw [← Finset.mul_sum, dual_sum i u u' hu _ hw I hI]
  · simp [hw I hI]
end PositivityTheory.Xgp.W
