-- Prove2me | Definitions.hex_a5.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatSectionGrowthBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatSectionGrowthBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:33:20.294149+00:00
-- url     : https://prove2.me/theorems/a5edb83d-2faa-51a2-a8c7-f039862798ce
-- title:
--   Flat Section Growth Bound
-- statement:
--   Definitions and structural lemmas for Flat Section Growth Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatSectionGrowthBound.lean

import Mathlib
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
namespace GlobalTheory.CompanionTheory.EisTerm
end GlobalTheory.CompanionTheory.EisTerm


