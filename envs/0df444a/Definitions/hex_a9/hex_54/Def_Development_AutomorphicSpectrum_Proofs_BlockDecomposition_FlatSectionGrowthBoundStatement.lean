-- Prove2me | Definitions.hex_a9.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatSectionGrowthBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatSectionGrowthBoundStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:44:49.501307+00:00
-- url     : https://prove2.me/theorems/a95416dc-dd51-5c50-94ff-7b6022d217a5
-- title:
--   Flat Section Growth Bound Statement
-- statement:
--   Definitions and structural lemmas for Flat Section Growth Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatSectionGrowthBoundStatement.lean

import Mathlib
import Definitions.hex_a5.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatSectionGrowthBound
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


