-- Prove2me | Definitions.hex_f6.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AeFibrePointsCardEqDegree
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AeFibrePointsCardEqDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:38:05.249528+00:00
-- url     : https://prove2.me/theorems/f6f05d38-b306-54d3-b853-2581c7965f63
-- title:
--   Ae Fibre Points Card Eq Degree
-- statement:
--   Definitions and structural lemmas for Ae Fibre Points Card Eq Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AeFibrePointsCardEqDegree.lean

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_bc.hex_14.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BallAverageFibreCountStatement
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


