-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.ShellSummation.min_le_bnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:12:01.239741+00:00
-- url     : https://prove2.me/submissions/dd813209-2cc4-4c31-80a8-f31f0b658b1a

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_ca.hex_1f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_VolumeShellOf
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open PositivityTheory.AdelicQuotientData.ShellSummation
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.ShellSummation
theorem _root_.solution (a ε D : ℝ) (ha : 0 < a) (hε : 0 < ε) (hD : 0 < D) (j : ℤ)
    (h1 : Real.exp (a * j) ≤ D) (h2 : D < Real.exp (a * j) * Real.exp a) :
    min D D⁻¹ ^ ε ≤ Real.exp (a * ε) * Real.exp (-(a * ε) * |(j : ℝ)|) := by
  have key : min D D⁻¹ ≤ Real.exp (a - a * |(j : ℝ)|) := by
    rcases le_or_gt 0 (j : ℝ) with hj | hj
    · rw [abs_of_nonneg hj]
      calc min D D⁻¹ ≤ D⁻¹ := min_le_right _ _
        _ ≤ (Real.exp (a * j))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
        _ = Real.exp (-(a * j)) := (Real.exp_neg _).symm
        _ ≤ Real.exp (a - a * j) := Real.exp_le_exp.mpr (by linarith)
    · rw [abs_of_neg hj]
      calc min D D⁻¹ ≤ D := min_le_left _ _
        _ ≤ Real.exp (a * j) * Real.exp a := h2.le
        _ = Real.exp (a - a * -(j : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  calc min D D⁻¹ ^ ε ≤ Real.exp (a - a * |(j : ℝ)|) ^ ε :=
        Real.rpow_le_rpow (le_min hD.le (inv_nonneg.mpr hD.le)) key hε.le
    _ = Real.exp ((a - a * |(j : ℝ)|) * ε) := (Real.exp_mul _ _).symm
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
end PositivityTheory.AdelicQuotientData.ShellSummation
