-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.minor_w_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T03:56:30.252153+00:00
-- url     : https://prove2.me/submissions/6774b568-9663-4767-862e-e9ffc6a66792

import Mathlib
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Definitions.hex_0d.hex_90.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenHoloPreimage
import Definitions.hex_d4.hex_51.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LognormOrbit
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_69.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_one
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_e4.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul_of_support
import Theorems.hex_86.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_omIdx
import Theorems.hex_b2.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_wIdx
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {N j : ℕ}
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution {h : Matrix (Fin N) (Fin N) ℂ} (hh : IsBlockDiag j h) (hd : h.det ≠ 0) :
    minorIJ h (wIdx N j) (wIdx N j) ≠ 0 ∧ minorIJ h (omIdx N j) (omIdx N j) ≠ 0 := by
  have h1 := MinorCalc.minorIJ_mul_of_support h⁻¹ h (wIdx N j) _ (MinorCalc.support_wIdx hh)
  have h2 := MinorCalc.minorIJ_mul_of_support h⁻¹ h (omIdx N j) _ (MinorCalc.support_omIdx hh)
  rw [Matrix.nonsing_inv_mul _ hd.isUnit, CPts.minorIJ_one] at h1 h2
  exact ⟨right_ne_zero_of_mul_eq_one h1.symm, right_ne_zero_of_mul_eq_one h2.symm⟩
end PositivityTheory.Xgp.c_sqsys
