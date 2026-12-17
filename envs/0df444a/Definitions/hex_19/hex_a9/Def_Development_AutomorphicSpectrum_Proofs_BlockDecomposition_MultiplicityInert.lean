-- Prove2me | Definitions.hex_19.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityInert
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityInert
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:40:02.079301+00:00
-- url     : https://prove2.me/theorems/19a9b7b6-a316-5f8c-ad44-b35e1176d68c
-- title:
--   Multiplicity Inert
-- statement:
--   Definitions and structural lemmas for Multiplicity Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityInert.lean

import Mathlib
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_SplitPlaceGeneratorPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC
namespace GlobalTheory.CompanionTheory.MuInertPlace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.CompanionTheory.MuInertPlace


