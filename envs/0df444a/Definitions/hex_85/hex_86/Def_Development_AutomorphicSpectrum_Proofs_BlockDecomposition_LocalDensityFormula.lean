-- Prove2me | Definitions.hex_85.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:19:15.810394+00:00
-- url     : https://prove2.me/theorems/8586ce81-9a31-5fca-991a-94f89dfb69be
-- title:
--   Local Density Formula
-- statement:
--   Definitions and structural lemmas for Local Density Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityFormula.lean

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_c0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanBinaryGramDensity
import Definitions.hex_57.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBinaryGramIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open PositivityTheory.Rg.Base1 PositivityTheory.SiegelWeilFormula.Densx
open scoped TensorProduct ENNReal NNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.RankOne
end GlobalTheory.CompanionTheory.SW.RankOne
end


