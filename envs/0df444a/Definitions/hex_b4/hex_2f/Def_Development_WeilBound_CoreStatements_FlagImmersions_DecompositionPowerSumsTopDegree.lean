-- Prove2me | Definitions.hex_b4.hex_2f.Def_Development_WeilBound_CoreStatements_FlagImmersions_DecompositionPowerSumsTopDegree
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_DecompositionPowerSumsTopDegree
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:27:28.323521+00:00
-- url     : https://prove2.me/theorems/b42ff399-91e4-4da0-adf3-d86f033361a0
-- title:
--   Decomposition Power Sums Top Degree
-- statement:
--   Definitions and structural lemmas for Decomposition Power Sums Top Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DecompositionPowerSumsTopDegree.lean

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_fb.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvAboveTopGeneral
import Definitions.hex_76.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvAboveTop
import Definitions.hex_1b.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvIdealComponent
import Definitions.hex_e9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvIdealRepresentation
import Definitions.hex_f8.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvMonomialReduction
import Definitions.hex_09.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvPolynomialReduction
import Definitions.hex_c9.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvStaircaseComponent
import Definitions.hex_fe.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvStaircaseDegree
import Definitions.hex_a1.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvStepReduction
import Definitions.hex_c5.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PHomogeneousComponentMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top


