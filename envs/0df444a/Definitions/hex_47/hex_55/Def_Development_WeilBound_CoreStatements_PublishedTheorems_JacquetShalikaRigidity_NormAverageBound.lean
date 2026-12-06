-- Prove2me | Definitions.hex_47.hex_55.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_NormAverageBound
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_NormAverageBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:14.348979+00:00
-- url     : https://prove2.me/theorems/47559058-b399-5428-9999-1c96fbb5c03e
-- title:
--   Norm Average Bound
-- statement:
--   Definitions and structural lemmas for Norm Average Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/NormAverageBound.lean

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
namespace NormAverageBound
end NormAverageBound
end PositivityTheory.AdelicQuotientData
end


