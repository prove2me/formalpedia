-- Prove2me | Definitions.hex_ba.hex_39.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_DminNonneg
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_DminNonneg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:51:49.791251+00:00
-- url     : https://prove2.me/theorems/ba39a622-ce12-548c-a180-7029981aa4b6
-- title:
--   Dmin Nonneg
-- statement:
--   Definitions and structural lemmas for Dmin Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/DminNonneg.lean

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
namespace PKIR
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
end PKIR
end PositivityTheory.AdelicQuotientData
end


