-- Prove2me | Definitions.hex_18.hex_e0.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_RowsCompactSum
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_RowsCompactSum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T20:55:50.7661+00:00
-- url     : https://prove2.me/theorems/18e04b90-ab2a-5233-9972-a4b46673e5db
-- title:
--   Rows Compact Sum
-- statement:
--   Definitions and structural lemmas for Rows Compact Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/RowsCompactSum.lean

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_af.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicGLHomeomorphInfiniteFinite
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
namespace RowsCompactSum
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
end RowsCompactSum
end PositivityTheory.AdelicQuotientData
end


