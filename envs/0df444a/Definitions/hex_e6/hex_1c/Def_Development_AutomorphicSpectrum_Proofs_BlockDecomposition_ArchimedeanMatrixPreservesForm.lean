-- Prove2me | Definitions.hex_e6.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMatrixPreservesForm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMatrixPreservesForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:49:04.066744+00:00
-- url     : https://prove2.me/theorems/e61c6907-9a9d-5ba9-8980-b291f3b6065e
-- title:
--   Archimedean Matrix Preserves Form
-- statement:
--   Definitions and structural lemmas for Archimedean Matrix Preserves Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanMatrixPreservesForm.lean

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_78.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeisenbergCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.CompanionTheory.CFin
end GlobalTheory.CompanionTheory.CFin


