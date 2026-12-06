-- Prove2me | Definitions.hex_20.hex_15.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_AdmissibleVectors
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_AdmissibleVectors
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:51:50.109655+00:00
-- url     : https://prove2.me/theorems/20156f52-1eac-5a85-8f97-c32a7e6e9886
-- title:
--   Admissible Vectors
-- statement:
--   Definitions and structural lemmas for Admissible Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/AdmissibleVectors.lean

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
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
namespace PositivityTheory.AdelicQuotientData
namespace AdmissibleVectors
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
end AdmissibleVectors
end PositivityTheory.AdelicQuotientData
end


