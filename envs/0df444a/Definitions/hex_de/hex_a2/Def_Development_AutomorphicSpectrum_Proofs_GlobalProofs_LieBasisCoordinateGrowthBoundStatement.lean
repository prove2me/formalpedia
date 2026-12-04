-- Prove2me | Definitions.hex_de.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieBasisCoordinateGrowthBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieBasisCoordinateGrowthBoundStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:48.722784+00:00
-- url     : https://prove2.me/theorems/dea2d8a9-5363-5d51-9f31-4c4f71478044
-- title:
--   Lie Basis Coordinate Growth Bound Statement
-- statement:
--   Definitions and structural lemmas for Lie Basis Coordinate Growth Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBoundStatement.lean

import Mathlib
import Definitions.hex_ce.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieBasisCoordinateGrowthBound
import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff


