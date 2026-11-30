-- Prove2me | Definitions.hex_a1.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodenseStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodenseStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:12:31.136966+00:00
-- url     : https://prove2.me/theorems/a19ebcbf-e366-47de-b2de-47d65469747b
-- title:
--   Section Boundary Closed And Codense Statement
-- statement:
--   Definitions and structural lemmas for Section Boundary Closed And Codense Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SectionBoundaryClosedAndCodenseStatement.lean

import Mathlib
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
import Definitions.hex_60.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncBoundaryCoordinateChartStatement
import Definitions.hex_b4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DenseCoordinateTorusStatement
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff


