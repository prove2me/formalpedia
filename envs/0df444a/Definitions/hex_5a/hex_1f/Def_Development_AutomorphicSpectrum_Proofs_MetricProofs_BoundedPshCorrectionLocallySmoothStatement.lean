-- Prove2me | Definitions.hex_5a.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BoundedPshCorrectionLocallySmoothStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_BoundedPshCorrectionLocallySmoothStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:43:40.848936+00:00
-- url     : https://prove2.me/theorems/5a1f4fec-5c9b-417e-b8d2-16eb02b1e1d2
-- title:
--   Bounded Psh Correction Locally Smooth Statement
-- statement:
--   Definitions and structural lemmas for Bounded Psh Correction Locally Smooth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BoundedPshCorrectionLocallySmoothStatement.lean

import Mathlib
import Definitions.hex_2f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BoundedPshCorrectionLocallySmooth
import Definitions.hex_33.hex_76.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonReproducesHarmonicStatement
import Definitions.hex_7f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonSmoothStatement
import Definitions.hex_b4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DenseCoordinateTorusStatement
import Definitions.hex_c6.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviFlatSeparatelyHarmonicStatement
import Definitions.hex_60.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncBoundaryCoordinateChartStatement
import Definitions.hex_a1.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodenseStatement
import Definitions.hex_28.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothInCompatibleChartStatement
import Definitions.hex_14.hex_22.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnOfChartCompositionStatement
import Definitions.hex_23.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviZeroInCompatibleChartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open scoped ContDiff


