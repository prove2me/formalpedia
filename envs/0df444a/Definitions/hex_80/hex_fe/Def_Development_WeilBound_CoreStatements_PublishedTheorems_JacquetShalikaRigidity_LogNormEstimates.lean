-- Prove2me | Definitions.hex_80.hex_fe.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LogNormEstimates
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LogNormEstimates
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T19:19:17.628825+00:00
-- url     : https://prove2.me/theorems/80fe1440-f81d-581a-b512-664e5ab3a9af
-- title:
--   Log Norm Estimates
-- statement:
--   Definitions and structural lemmas for Log Norm Estimates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LogNormEstimates.lean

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
namespace LogNormEstimates
end LogNormEstimates
end PositivityTheory.AdelicQuotientData
end


