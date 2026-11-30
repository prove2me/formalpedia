-- Prove2me | Definitions.hex_61.hex_79.Def_Development_WeilBound_CoreStatements_ThetaDilations_BoundedA
-- name    : Development_WeilBound_CoreStatements_ThetaDilations_BoundedA
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T04:07:03.473313+00:00
-- url     : https://prove2.me/theorems/6179c959-ee0f-52e7-8efc-28fb7e4635e0
-- title:
--   Bounded A
-- statement:
--   Definitions and structural lemmas for Bounded A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/BoundedA.lean

import Definitions.hex_ec.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_Bounded
import Definitions.hex_bd.hex_b5.Def_Development_WeilBound_CoreStatements_ThetaDilations_FstarDil
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_02.hex_59.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemmaStatement
import Definitions.hex_f4.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariantStatement
import Definitions.hex_5f.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionWhittakerEquivariantStatement
import Definitions.hex_42.hex_dc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_QuadraticLevelSetDensityStatement
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_21.hex_45.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilOperatorIntegralInvarianceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
namespace PositivityTheory.PlacePermOperatorBicommutantSpan
end PositivityTheory.PlacePermOperatorBicommutantSpan


