-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.FundamentalDomainCentre.adeles_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:27:52.484079+00:00
-- url     : https://prove2.me/submissions/f65a9124-5f99-45ea-aed7-c82ddf55a2c7

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_36.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_FundamentalDomainCentre
import Theorems.hex_36.hex_c7.Thm_PositivityTheory_AdelicQuotientData_FundamentalDomainCentre_degree_rank_pos
import Theorems.hex_17.hex_1e.Thm_PositivityTheory_AdelicQuotientData_FundamentalDomainCentre_dt_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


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
attribute [local instance] GlobalTheory.CuspRep.CuspidalL2GL.discreteTopology_latticeGL
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
theorem _root_.solution (hD : D0) (hk : 1 ≤ k) : Nontrivial (Ad E) := by
  refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
  haveI : Subsingleton (Ad E) := subsingleton_of_zero_eq_one h01
  have h1 : splitCentre E k 1 = 1 := by
    first
    | exact Units.ext (Matrix.ext fun i j => Subsingleton.elim _ _)
    | exact Subsingleton.elim _ _
  have h2 : Dt (splitCentre E k 1) = Real.exp ((k : ℝ) * (Module.finrank ℚ E : ℝ) * 1) :=
    (hD E k).2.2.2.2.2.2.1 1
  rw [h1, dt_one (E := E) (k := k) hD] at h2
  have h3 := Real.exp_lt_exp.2
    (show (0 : ℝ) < (k : ℝ) * (Module.finrank ℚ E : ℝ) * 1 by rw [mul_one]; exact degree_rank_pos (E := E) hk)
  rw [Real.exp_zero] at h3
  linarith
end PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
