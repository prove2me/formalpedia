-- Prove2me | solution 1 for PositivityTheory.Xgp.W.minor_updateCol_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:57:58.186584+00:00
-- url     : https://prove2.me/submissions/518ff86e-dc1a-48b8-8a4e-b629b0dc6c53

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp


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
theorem _root_.solution (A : Matrix (Fin N) (Fin N) R) (I J : Finset (Fin N)) {c : Fin N} (hc : c ∈ J)
    (β δ : R) (v w : Fin N → R) :
    minorIJ (A.updateCol c (β • v + δ • w)) I J =
      β * minorIJ (A.updateCol c v) I J + δ * minorIJ (A.updateCol c w) I J := by
  unfold minorIJ
  split_ifs with e
  · have hr : c ∈ Set.range (J.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hc
    obtain ⟨x₀, rfl⟩ := hr
    have key : ∀ u : Fin N → R, (A.updateCol (J.orderEmbOfFin rfl x₀) u).submatrix (I.orderEmbOfFin e)
        (J.orderEmbOfFin rfl) = (A.submatrix (I.orderEmbOfFin e) (J.orderEmbOfFin rfl)).updateCol x₀
          (u ∘ I.orderEmbOfFin e) := fun u => by
      ext x y
      simp only [submatrix_apply, updateCol_apply, (J.orderEmbOfFin rfl).injective.eq_iff, Function.comp]
    rw [key, key, key, show (β • v + δ • w) ∘ I.orderEmbOfFin e = β • (v ∘ I.orderEmbOfFin e) +
      δ • (w ∘ I.orderEmbOfFin e) from rfl, det_updateCol_add, det_updateCol_smul, det_updateCol_smul]
  · simp
end PositivityTheory.Xgp.W
