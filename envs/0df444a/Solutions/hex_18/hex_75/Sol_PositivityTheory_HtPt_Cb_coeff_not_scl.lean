-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.coeff_not_scl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:39:24.308571+00:00
-- url     : https://prove2.me/submissions/af5bf3cd-e198-40a9-b7a9-7e06a9dcd567

import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Theorems.hex_10.hex_0c.Thm_PositivityTheory_HtPt_Cb_hasSubst_w
import Theorems.hex_3e.hex_6b.Thm_PositivityTheory_HtPt_Cb_prod_w

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {σ : Type} [Finite σ]
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution {w : σ → ℕ} (hw : ∀ s, w s ≠ 0) (g : MvPowerSeries σ R) (e : σ →₀ ℕ)
    (he : ∀ m, e ≠ scl w m) :
    coeff e (subst (fun s => (X s : MvPowerSeries σ R) ^ w s) g) = 0 := by
  classical
  rw [coeff_subst (hasSubst_w hw)]
  refine finsum_eq_zero_of_forall_eq_zero fun m => ?_
  rw [prod_w, coeff_monomial, if_neg (he m), smul_zero]
end PositivityTheory.HtPt.Cb
