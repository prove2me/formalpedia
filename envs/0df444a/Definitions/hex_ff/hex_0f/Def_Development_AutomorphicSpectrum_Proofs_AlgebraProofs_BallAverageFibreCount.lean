-- Prove2me | Definitions.hex_ff.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BallAverageFibreCount
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BallAverageFibreCount
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:11:24.148875+00:00
-- url     : https://prove2.me/theorems/ff0f1faf-4ede-5797-9c4b-8e54f9d231b0
-- title:
--   Ball Average Fibre Count
-- statement:
--   Definitions and structural lemmas for Ball Average Fibre Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/BallAverageFibreCount.lean

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_75.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FibreCountRotationInvariantStatement
import Definitions.hex_98.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOverStatement
import Definitions.hex_3a.hex_f5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TXgzChowMahlerE0reduce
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


