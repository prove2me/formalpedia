-- Prove2me | Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotentVariant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotentVariant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:02:54.092878+00:00
-- url     : https://prove2.me/theorems/8b98c704-4a45-5c6f-96c8-2e7050f5a7a0
-- title:
--   Subquotient Of Non Nilpotent Variant
-- statement:
--   Definitions and structural lemmas for Subquotient Of Non Nilpotent Variant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubquotientOfNonNilpotentVariant.lean

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SubOfEig
import Definitions.hex_06.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HkMemFixed
import Definitions.hex_1e.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotent
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SmGL GlobalTheory.PRep PositivityTheory.Rg.BcN.F2
namespace GlobalTheory.CompanionTheory.HeckeSub
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.CompanionTheory.HeckeSub


