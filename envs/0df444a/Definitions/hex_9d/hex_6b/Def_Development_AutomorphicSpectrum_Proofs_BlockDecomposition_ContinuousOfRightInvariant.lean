-- Prove2me | Definitions.hex_9d.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfRightInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfRightInvariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:04:02.802946+00:00
-- url     : https://prove2.me/theorems/9d6b18f6-3786-5d71-80c5-0d58fe046c04
-- title:
--   Continuous Of Right Invariant
-- statement:
--   Definitions and structural lemmas for Continuous Of Right Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOfRightInvariant.lean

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
open NumberField IsDedekindDomain Matrix MeasureTheory Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open scoped Classical
namespace GlobalTheory.CompanionTheory.AdelCont
open PositivityTheory.Rg.Tf.Loc (twConj)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
end GlobalTheory.CompanionTheory.AdelCont
end


