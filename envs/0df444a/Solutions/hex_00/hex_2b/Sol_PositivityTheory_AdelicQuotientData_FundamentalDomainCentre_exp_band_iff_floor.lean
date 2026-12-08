-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.FundamentalDomainCentre.exp_band_iff_floor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:44:38.69619+00:00
-- url     : https://prove2.me/submissions/1b3c2606-21a8-4099-b203-bf5969241768

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_36.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_FundamentalDomainCentre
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
theorem _root_.solution {c L : ℝ} (hc : 0 < c) (n : ℤ) :
    (1 ≤ Real.exp (c * ((-n : ℤ) : ℝ)) * Real.exp L ∧
      Real.exp (c * ((-n : ℤ) : ℝ)) * Real.exp L < Real.exp (c * 1)) ↔ n = ⌊L / c⌋ := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [← Real.exp_add, Real.one_le_exp_iff] at h1
    rw [← Real.exp_add, Real.exp_lt_exp] at h2
    rw [eq_comm, Int.floor_eq_iff, le_div_iff₀ hc, div_lt_iff₀ hc]
    push_cast at h1 h2
    constructor
    · first | linarith | nlinarith
    · first | linarith | nlinarith
  · intro h
    rw [eq_comm, Int.floor_eq_iff, le_div_iff₀ hc, div_lt_iff₀ hc] at h
    obtain ⟨h1, h2⟩ := h
    rw [← Real.exp_add, Real.one_le_exp_iff, Real.exp_lt_exp]
    push_cast
    constructor
    · first | linarith | nlinarith
    · first | linarith | nlinarith
end PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
