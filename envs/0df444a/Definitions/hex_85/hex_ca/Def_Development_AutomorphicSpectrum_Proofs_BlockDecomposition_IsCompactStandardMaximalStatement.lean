-- Prove2me | Definitions.hex_85.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactStandardMaximalStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactStandardMaximalStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T19:25:26.574215+00:00
-- url     : https://prove2.me/theorems/85ca9ca4-3db7-57f7-90e0-a0182091471f
-- title:
--   Is Compact Standard Maximal Statement
-- statement:
--   Definitions and structural lemmas for Is Compact Standard Maximal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactStandardMaximalStatement.lean

import Mathlib
import Definitions.hex_7a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactStandardMaximal
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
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


