-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.lin_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:38:10.666485+00:00
-- url     : https://prove2.me/submissions/f1b1562d-9c58-4f2e-adf3-cecad16b977c

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Theorems.hex_b2.hex_5e.Thm_PositivityTheory_HtPt_Cb_ccev
import Theorems.hex_81.hex_a5.Thm_PositivityTheory_HtPt_Cb_d2
import Theorems.hex_18.hex_63.Thm_PositivityTheory_HtPt_Cb_cc_pderiv
import Theorems.hex_4c.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_jac
import Theorems.hex_e1.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ez_dx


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
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (G : FGLaw R d) {φ ψ : Pt R 1 d} (hφ : Z φ) (hψ : Z ψ) :
    lin (G.add φ ψ) 1 = lin φ 1 + lin ψ 1 := by
  ext i j
  have h0 : ∀ c, constantCoeff (pderiv R ((0 : Fin 2), c) (G.F i)) = if i = c then 1 else 0 := fun c => by
    have := congrArg constantCoeff (LogPf.ez_dx G i c)
    rw [ccev (by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep))] at this
    rw [this]; split_ifs <;> simp
  have h1 : ∀ c, constantCoeff (pderiv R ((1 : Fin 2), c) (G.F i)) = if i = c then 1 else 0 := fun c => by
    have := LogPf.cc_jac G i c
    rwa [LogPf.Jac, ccev (by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep))] at this
  change coeff _ (ev ![φ, ψ] (G.F i)) = _
  rw [← cc_pderiv, d2 hφ hψ, map_add, map_sum, map_sum]
  simp only [map_mul, ccev (show ZZ ![φ, ψ] by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep)), h0, h1]
  simp [cc_pderiv, lin]
end PositivityTheory.HtPt.Cb
