-- Prove2me | Definitions.hex_90.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceTestFunctions
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceTestFunctions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:13.788487+00:00
-- url     : https://prove2.me/theorems/90b3ad6f-e553-58cd-9365-75eb73fab8cd
-- title:
--   Existence Test Functions
-- statement:
--   Definitions and structural lemmas for Existence Test Functions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceTestFunctions.lean

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_55.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.SW.BaseTest
section Alg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}
end Alg
section Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end Loc
end GlobalTheory.CompanionTheory.SW.BaseTest


