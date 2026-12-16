-- Prove2me | Definitions.hex_bc.hex_14.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BallAverageFibreCountStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BallAverageFibreCountStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:37:47.697319+00:00
-- url     : https://prove2.me/theorems/bc14d5a2-f1ca-5ea1-be04-fb2b68e6841f
-- title:
--   Ball Average Fibre Count Statement
-- statement:
--   Definitions and structural lemmas for Ball Average Fibre Count Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/BallAverageFibreCountStatement.lean

import Mathlib
import Definitions.hex_ff.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BallAverageFibreCount
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_75.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FibreCountRotationInvariantStatement
import Definitions.hex_98.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal


