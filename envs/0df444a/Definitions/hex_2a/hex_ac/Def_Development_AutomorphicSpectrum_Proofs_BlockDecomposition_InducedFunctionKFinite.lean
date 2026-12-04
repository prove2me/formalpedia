-- Prove2me | Definitions.hex_2a.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKFinite
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:24:24.960433+00:00
-- url     : https://prove2.me/theorems/2aac1fa6-9f30-5f44-88e8-bb4888baf32a
-- title:
--   Induced Function KFinite
-- statement:
--   Definitions and structural lemmas for Induced Function KFinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionKFinite.lean

import Mathlib
import Definitions.hex_29.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddSingle
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


