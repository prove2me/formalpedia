-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.act_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:30:27.30358+00:00
-- url     : https://prove2.me/submissions/616571a7-8e16-455a-91a6-0a45a5101c4c

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Theorems.hex_15.hex_6d.Thm_PositivityTheory_HtPt_Cb_mul_act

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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}
variable (G : FGLaw R d) {x y z : Pt R n d}
variable {G} {O : Type} [CommRing O] (A : OAct O G)
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (a b : O) (hx : Z x) :
    comp1 (A.act a) (comp1 (A.act b) x) = comp1 (A.act b) (comp1 (A.act a) x) := by
  rw [← mul_act A a b hx, ← mul_act A b a hx, mul_comm]
end PositivityTheory.HtPt.Cb
