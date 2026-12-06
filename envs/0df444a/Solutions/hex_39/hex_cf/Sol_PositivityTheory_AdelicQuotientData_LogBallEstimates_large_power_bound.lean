-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.LogBallEstimates.large_power_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:26:02.915949+00:00
-- url     : https://prove2.me/submissions/32dbef6b-0338-4582-9d7f-cb1c01b63738

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_4c.hex_53.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LogBallEstimates
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.LogBallEstimates
namespace PositivityTheory.AdelicQuotientData.LogBallEstimates
theorem _root_.solution {t σ c C : ℝ} {M : ℕ} (ht : 1 ≤ t) (hM : σ + 1 ≤ M) (hc : 0 ≤ c)
    (h : c ≤ C * (t ^ M)⁻¹) : c * t ^ σ ≤ |C| * min t t⁻¹ ^ (1 : ℝ) := by
  have t0 : 0 < t := by linarith
  rw [min_eq_right ((inv_le_one_of_one_le₀ ht).trans ht), Real.rpow_one]
  have h1 : t ^ σ * t ≤ t ^ M := by
    rw [← Real.rpow_add_one t0.ne', ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht hM
  have hp : 0 < t ^ M := by positivity
  have h2 : c ≤ |C| * (t ^ M)⁻¹ := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h3 : t ^ σ ≤ t ^ M * t⁻¹ := by
    rw [le_mul_inv_iff₀ t0]; exact h1
  calc c * t ^ σ ≤ |C| * (t ^ M)⁻¹ * t ^ σ := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = |C| * ((t ^ M)⁻¹ * t ^ σ) := by ring
    _ ≤ |C| * ((t ^ M)⁻¹ * (t ^ M * t⁻¹)) := by gcongr
    _ = |C| * t⁻¹ := by field_simp
end PositivityTheory.AdelicQuotientData.LogBallEstimates
