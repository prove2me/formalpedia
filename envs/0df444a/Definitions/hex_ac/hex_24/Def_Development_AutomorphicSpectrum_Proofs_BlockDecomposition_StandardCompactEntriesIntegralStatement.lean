-- Prove2me | Definitions.hex_ac.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactEntriesIntegralStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactEntriesIntegralStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:37:31.786656+00:00
-- url     : https://prove2.me/theorems/ac240e19-0b89-5f09-a6f3-68b1b63868a3
-- title:
--   Standard Compact Entries Integral Statement
-- statement:
--   Definitions and structural lemmas for Standard Compact Entries Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardCompactEntriesIntegralStatement.lean

import Mathlib
import Definitions.hex_1f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactEntriesIntegral
import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH


