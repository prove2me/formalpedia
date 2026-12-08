-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.FundamentalDomainCentre.split_centre_band_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:26:03.896349+00:00
-- url     : https://prove2.me/submissions/135e6337-ca48-4806-9c14-8e3936c25d2c

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_36.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_FundamentalDomainCentre
import Theorems.hex_36.hex_c7.Thm_PositivityTheory_AdelicQuotientData_FundamentalDomainCentre_degree_rank_pos
import Theorems.hex_bb.hex_b1.Thm_PositivityTheory_AdelicQuotientData_FundamentalDomainCentre_dt_split_centre_zpow
import Theorems.hex_00.hex_2b.Thm_PositivityTheory_AdelicQuotientData_FundamentalDomainCentre_exp_band_iff_floor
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
theorem _root_.solution (hD : D0) (hk : 1 ≤ k) (n : ℤ) (g : GA E k) :
    splitCentre E k 1 ^ (-n) * g ∈ band E k ↔
      n = ⌊Real.log (Dt g) / ((k : ℝ) * (Module.finrank ℚ E : ℝ))⌋ := by
  obtain ⟨hpos, hmul, -⟩ := hD E k
  have e2 : Dt (splitCentre E k 1) = Real.exp ((k : ℝ) * (Module.finrank ℚ E : ℝ) * 1) :=
    (hD E k).2.2.2.2.2.2.1 1
  show (1 ≤ Dt (splitCentre E k 1 ^ (-n) * g) ∧ Dt (splitCentre E k 1 ^ (-n) * g) < Dt (splitCentre E k 1)) ↔ _
  rw [hmul, dt_split_centre_zpow (E := E) (k := k) hD, e2]
  have h := exp_band_iff_floor (degree_rank_pos (E := E) hk) n (L := Real.log (Dt g))
  rw [Real.exp_log (hpos g)] at h
  exact h
end PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
