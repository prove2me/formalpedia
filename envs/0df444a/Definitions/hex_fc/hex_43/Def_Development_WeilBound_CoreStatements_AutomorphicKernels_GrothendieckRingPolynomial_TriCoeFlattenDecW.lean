-- Prove2me | Definitions.hex_fc.hex_43.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriCoeFlattenDecW
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriCoeFlattenDecW
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:56:01.783303+00:00
-- url     : https://prove2.me/theorems/fc43aca4-5bf0-5b03-a0e6-eb20c7f81179
-- title:
--   Tri Coe Flatten Dec W
-- statement:
--   Definitions and structural lemmas for Tri Coe Flatten Dec W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/TriCoeFlattenDecW.lean

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_0e.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsRepOrderedWordOccursStatement
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursOfSubquotientStatement
import Definitions.hex_01.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedWordLettersCuspidalStatement
import Definitions.hex_c3.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsMutualShuffleEqStatement
import Definitions.hex_8e.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleWeightSquareLengthLtStatement
import Definitions.hex_94.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShufflePermFlattenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
set_option synthInstance.maxHeartbeats 400000
namespace PositivityTheory.Groth
section TriLemmas
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end TriLemmas
end PositivityTheory.Groth
end


