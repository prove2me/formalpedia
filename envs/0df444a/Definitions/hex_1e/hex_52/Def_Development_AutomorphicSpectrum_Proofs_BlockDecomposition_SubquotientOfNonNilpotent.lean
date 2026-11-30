-- Prove2me | Definitions.hex_1e.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:47:32.523583+00:00
-- url     : https://prove2.me/theorems/1e52154c-0fdf-5e3f-a360-e99027d993f8
-- title:
--   Subquotient Of Non Nilpotent
-- statement:
--   Definitions and structural lemmas for Subquotient Of Non Nilpotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubquotientOfNonNilpotent.lean

import Mathlib
import Definitions.hex_69.hex_77.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SubOfNonNil
import Definitions.hex_06.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HkMemFixed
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


