-- Prove2me | Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:07.215099+00:00
-- url     : https://prove2.me/theorems/e9b252a1-6c90-53cc-9033-a489cbcbcdbd
-- title:
--   Scalar Action Fifth Real
-- statement:
--   Definitions and structural lemmas for Scalar Action Fifth Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
namespace GlobalTheory.CompanionTheory.CapScal
open Polynomial
variable {H : Type} [AddCommGroup H] [Module ℂ H] {n : ℕ}
end GlobalTheory.CompanionTheory.CapScal


