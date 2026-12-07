-- Prove2me | Definitions.hex_01.hex_36.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_FundamentalDomainCentre
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_FundamentalDomainCentre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T22:20:43.401559+00:00
-- url     : https://prove2.me/theorems/0136e117-d5e6-5f52-b00c-6067bf0cc63c
-- title:
--   Fundamental Domain Centre
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/FundamentalDomainCentre.lean

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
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
namespace PositivityTheory.AdelicQuotientData
namespace FundamentalDomainCentre
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
abbrev fdL (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (k : ℕ) : Set (GA E k) :=
  GlobalTheory.AutomorphicL2Unitary.stdDom (latticeGL E k)
abbrev rhoZ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (k : ℕ) : Measure (GA E k) :=
  Measure.sum fun n : ℤ => Measure.dirac (splitCentre E k 1 ^ (-n))
instance rhoZ_sFinite : SFinite (rhoZ E k) := by
  unfold rhoZ
  infer_instance
end FundamentalDomainCentre
end PositivityTheory.AdelicQuotientData
end


