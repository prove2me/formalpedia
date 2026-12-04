-- Prove2me | solution 1 for GlobalTheory.FreeWeightInFF.phiW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:52:35.7959+00:00
-- url     : https://prove2.me/submissions/63919f0d-5da0-45a6-85e4-a125f100afd3

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_05.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurablePhi
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_32.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuUnconditional
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_7c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SquareIntegrableSingularMetricOrderOne
import Theorems.hex_96.hex_5c.Thm_GlobalTheory_FreeWeightInFF_Wfree_eq_pnorm
import Theorems.hex_59.hex_e0.Thm_GlobalTheory_FreeWeightInFF_phiW_of_mem
import Theorems.hex_91.hex_5b.Thm_GlobalTheory_Up_DivInFFPf_sum_pnorm_pos
import Theorems.hex_e7.hex_3c.Thm_GlobalTheory_Up_pnorm_sq_eq_exp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FreeWeightInFF
open Filter GlobalTheory.Up GlobalTheory.Up.DivInFFPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r)
namespace GlobalTheory.FreeWeightInFF
theorem _root_.solution (n : ℕ) (h : Frame X.Ψ r → ℂ) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    (hs : ∃ k, Fl.s k x ≠ 0) :
    phiW Xa Fl G n h x = ENNReal.ofReal (‖h x‖ ^ 2) * Wfree Xa Fl G n x := by
  have hw := GlobalTheory.Up.DivInFFPf.sum_pnorm_pos (la := Xa.L) hx (Xa.w_nz x hx)
  have hs' := GlobalTheory.Up.DivInFFPf.sum_pnorm_pos (la := Xa.L) hx hs
  rw [phiW_of_mem Xa Fl G n h hx, Wfree_eq_pnorm Xa Fl G n hx,
    GlobalTheory.Up.pnorm_sq_eq_exp hx (G + n • Xa.L) h, ENNReal.ofReal_rpow_of_pos hw,
    ENNReal.ofReal_rpow_of_pos hs', ENNReal.ofReal_mul, ENNReal.ofReal_mul, ENNReal.ofReal_mul]
  · ring
  all_goals positivity
end GlobalTheory.FreeWeightInFF
