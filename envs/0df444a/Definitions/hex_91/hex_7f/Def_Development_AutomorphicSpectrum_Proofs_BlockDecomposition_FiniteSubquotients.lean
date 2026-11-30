-- Prove2me | Definitions.hex_91.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSubquotients
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSubquotients
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:48:05.899295+00:00
-- url     : https://prove2.me/theorems/917fe710-4f6e-5d33-b020-cdd08f1ea1ea
-- title:
--   Finite Subquotients
-- statement:
--   Definitions and structural lemmas for Finite Subquotients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSubquotients.lean

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SubOfEig
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SmGL GlobalTheory.PRep PositivityTheory.Rg.BcN.F2 GlobalTheory.JHMult
namespace GlobalTheory.CompanionTheory.RepFinSubq
variable {F G V W : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
end GlobalTheory.CompanionTheory.RepFinSubq


