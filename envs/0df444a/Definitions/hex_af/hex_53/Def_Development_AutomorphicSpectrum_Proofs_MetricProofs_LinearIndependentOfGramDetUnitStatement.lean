-- Prove2me | Definitions.hex_af.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentOfGramDetUnitStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentOfGramDetUnitStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T17:31:58.266461+00:00
-- url     : https://prove2.me/theorems/af531f4e-f76f-54f2-b4a1-bcc2c51dc4f4
-- title:
--   Linear Independent Of Gram Det Unit Statement
-- statement:
--   Definitions and structural lemmas for Linear Independent Of Gram Det Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LinearIndependentOfGramDetUnitStatement.lean

import Mathlib
import Definitions.hex_33.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentOfGramDetUnit
import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_e0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PPartRealSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder


