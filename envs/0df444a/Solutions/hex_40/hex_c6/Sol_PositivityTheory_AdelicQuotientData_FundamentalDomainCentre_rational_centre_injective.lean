-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.FundamentalDomainCentre.rational_centre_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:59:38.082489+00:00
-- url     : https://prove2.me/submissions/a9cc864b-8ee9-4c76-aaed-ea55a8df233c

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_36.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_FundamentalDomainCentre
import Theorems.hex_36.hex_c7.Thm_PositivityTheory_AdelicQuotientData_FundamentalDomainCentre_degree_rank_pos
import Theorems.hex_bb.hex_b1.Thm_PositivityTheory_AdelicQuotientData_FundamentalDomainCentre_dt_split_centre_zpow
import Theorems.hex_d8.hex_ae.Thm_PositivityTheory_AdelicQuotientData_FundamentalDomainCentre_rational_GL_injective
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
theorem _root_.solution (hD : D0) (hk : 1 ≤ k) {γ γ' : GL (Fin k) E} {n n' : ℤ}
    (h : ratGL E k γ * splitCentre E k 1 ^ n = ratGL E k γ' * splitCentre E k 1 ^ n') : γ = γ' ∧ n = n' := by
  obtain ⟨-, hmul, -, hrat, -⟩ := hD E k
  have h1 := congrArg Dt h
  rw [hmul, hmul, hrat, hrat, one_mul, one_mul, dt_split_centre_zpow (E := E) (k := k) hD,
    dt_split_centre_zpow (E := E) (k := k) hD] at h1
  have h2 : ((n : ℤ) : ℝ) = ((n' : ℤ) : ℝ) :=
    mul_left_cancel₀ (degree_rank_pos (E := E) hk).ne' (Real.exp_injective h1)
  have hn : n = n' := by exact_mod_cast h2
  subst hn
  exact ⟨rational_GL_injective hD hk (mul_right_cancel h), rfl⟩
end PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
