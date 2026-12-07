-- Prove2me | Definitions.hex_6f.hex_7c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PRSPole
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PRSPole
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:22:39.982566+00:00
-- url     : https://prove2.me/theorems/6f7cc0a1-9bf0-542f-a263-5ebc16b11196
-- title:
--   PRSPole
-- statement:
--   Definitions and structural lemmas for PRSPole, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PRSPole.lean

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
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
namespace PRSPole
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end PRSPole
end PositivityTheory.AdelicQuotientData
end


