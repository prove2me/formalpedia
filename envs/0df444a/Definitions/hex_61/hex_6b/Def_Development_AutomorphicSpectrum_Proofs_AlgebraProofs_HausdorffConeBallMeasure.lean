-- Prove2me | Definitions.hex_61.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HausdorffConeBallMeasure
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HausdorffConeBallMeasure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:07:45.666785+00:00
-- url     : https://prove2.me/theorems/616b84ef-a716-58f4-a38c-5a400aa01746
-- title:
--   Hausdorff Cone Ball Measure
-- statement:
--   Definitions and structural lemmas for Hausdorff Cone Ball Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HausdorffConeBallMeasure.lean

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_2b.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianProjectionConeCoareaStatement
import Definitions.hex_e1.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianProjectionBallIndicatorStatement
import Definitions.hex_e8.hex_d5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzChowMahlerFibreavg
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


