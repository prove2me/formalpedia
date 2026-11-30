-- Prove2me | Definitions.hex_7f.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionBoundaryNormalCrossing
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionBoundaryNormalCrossing
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-25T15:25:26.978805+00:00
-- url     : https://prove2.me/theorems/7fd2cad1-95e1-4cfc-8307-653c70c94dd7
-- title:
--   Snc Resolution Boundary Normal Crossing
-- statement:
--   Definitions and structural lemmas for Snc Resolution Boundary Normal Crossing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SncResolutionBoundaryNormalCrossing.lean

import Mathlib
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_fb.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChPrime
import Definitions.hex_e2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinimalPrimesOfMultihomogSupStatement
import Definitions.hex_82.hex_07.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularSystemOfParametersLocalRingStatement
import Definitions.hex_52.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncChartRegularAtConePointStatement
import Definitions.hex_b4.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncChartRegularWithBoundaryChoiceStatement
import Definitions.hex_38.hex_22.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncChartMultihomogOrderAtPointStatement
import Definitions.hex_ba.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UnitTimesParameterMonomialStatement
import Definitions.hex_b7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SymbolicPowerInAffineChartStatement
import Definitions.hex_f1.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SymbolicPowerFromAffineChartStatement
import Definitions.hex_b1.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncChartParametersAtConePointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Par
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Cmp
end GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Par


