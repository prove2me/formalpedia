-- Prove2me | Definitions.hex_c2.hex_19.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_LgCpt
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_LgCpt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T17:56:11.919472+00:00
-- url     : https://prove2.me/theorems/c2193113-22d8-5de1-afab-bcca38b714bc
-- title:
--   Lg Cpt
-- statement:
--   Definitions and structural lemmas for Lg Cpt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/LgCpt.lean

import Mathlib
import Definitions.hex_0d.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_RealTrOfAll
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace ComplexConjugate ContDiff
open PositivityTheory.RgTw (Mat G th IsThetaOp)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


