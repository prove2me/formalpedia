-- Prove2me | Definitions.hex_9f.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_MatrixEntryAbsSumUnitaryLieCoordinatesSplit
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_MatrixEntryAbsSumUnitaryLieCoordinatesSplit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:13:50.252838+00:00
-- url     : https://prove2.me/theorems/9f3ef4ea-8491-4795-965a-adf8760b44e4
-- title:
--   Matrix Entry Abs Sum Unitary Lie Coordinates Split
-- statement:
--   Definitions and structural lemmas for Matrix Entry Abs Sum Unitary Lie Coordinates Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/MatrixEntryAbsSumUnitaryLieCoordinatesSplit.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology
noncomputable def l1 {ι : Type} (p : MvPolynomial ι ℂ) : ℝ :=
  ∑ α ∈ p.support, ‖p.coeff α‖


