-- Prove2me | solution 1 for GlobalTheory.SecondLawGauge.pderiv_ev_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:12:23.327463+00:00
-- url     : https://prove2.me/submissions/97f96aac-d81e-4edf-819e-5b4a031a57ee

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_d4.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_WickOperatorVanishing
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvGermEvThreePoints
import Theorems.hex_ee.hex_9b.Thm_GlobalTheory_SecondLawGauge_pderiv_ev
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.SecondLawGauge
variable {k : Type} [CommRing k] {d : ℕ}
namespace GlobalTheory.SecondLawGauge
theorem _root_.solution {n : ℕ} (a : Fin n) (y : Pt k n d) (hy : GP y) (i : Fin d)
    (h : ∀ l, pderiv k (a, i) (y l) = 0) (f : PS k 2 d) :
    pderiv k (a, i) (ev ![pt k d a, y] f) = ev ![pt k d a, y] (pderiv k ((0 : Fin 2), i) f) := by
  rw [pderiv_ev _ (pair_points_zero_constant (gp_pt a) hy), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp [pt]
  · intro l _ hl
    unfold pt
    rw [pderiv_X_of_ne, mul_zero]
    intro e
    exact hl (congrArg Prod.snd e)
  · simp
end GlobalTheory.SecondLawGauge
