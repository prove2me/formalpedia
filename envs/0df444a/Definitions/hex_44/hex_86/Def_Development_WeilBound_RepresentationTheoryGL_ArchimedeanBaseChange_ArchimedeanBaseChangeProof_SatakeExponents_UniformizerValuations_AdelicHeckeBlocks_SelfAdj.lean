-- Prove2me | Definitions.hex_44.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_SelfAdj
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_SelfAdj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:04:03.62901+00:00
-- url     : https://prove2.me/theorems/44869d8b-6fef-56c2-9246-59991eb0af40
-- title:
--   Self Adj
-- statement:
--   Definitions and structural lemmas for Self Adj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/SelfAdj.lean

import Definitions.hex_ca.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelDecomposition
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveFinal
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdjKer0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.Rg.BcB.F.SelfK
open GlobalTheory.CompanionTheory.WaveMult.KerAdj
end PositivityTheory.Rg.BcB.F.SelfK
namespace PositivityTheory.Rg.BcB.F
attribute [local instance] borelG
end PositivityTheory.Rg.BcB.F


