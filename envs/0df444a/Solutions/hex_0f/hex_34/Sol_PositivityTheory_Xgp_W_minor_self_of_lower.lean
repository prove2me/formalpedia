-- Prove2me | solution 1 for PositivityTheory.Xgp.W.minor_self_of_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:53:29.211703+00:00
-- url     : https://prove2.me/submissions/8311df1e-231a-4707-9c18-3d5cc4f91912

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Theorems.hex_64.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_eq_det
import Theorems.hex_69.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_prod_mem_eq_prod_enum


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
variable {R : Type} [CommRing R]
namespace PositivityTheory.Xgp.W
theorem _root_.solution (B : Matrix (Fin N) (Fin N) R) (S : Finset (Fin N))
    (hB : ∀ a ∈ S, ∀ c ∈ S, a < c → B a c = 0) : minorIJ B S S = ∏ c ∈ S, B c c := by
  rw [minorIJ_eq_det B S S _ rfl rfl, det_of_lowerTriangular, prod_mem_eq_prod_enum S (fun c => B c c)]
  · rfl
  · intro x y hxy
    exact hB _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
      ((S.orderEmbOfFin rfl).strictMono hxy)
end PositivityTheory.Xgp.W
