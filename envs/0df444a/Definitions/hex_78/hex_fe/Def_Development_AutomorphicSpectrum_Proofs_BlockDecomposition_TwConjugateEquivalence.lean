-- Prove2me | Definitions.hex_78.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwConjugateEquivalence
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwConjugateEquivalence
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:03:11.330626+00:00
-- url     : https://prove2.me/theorems/78fedf13-7d6b-500e-80c8-6b18d120dbef
-- title:
--   Tw Conjugate Equivalence
-- statement:
--   Definitions and structural lemmas for Tw Conjugate Equivalence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjugateEquivalence.lean

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.BCT PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj TwConjugate)
namespace GlobalTheory.CompanionTheory.ClassBij
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.CompanionTheory.ClassBij
end


