-- Prove2me | Definitions.hex_69.hex_41.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AugmentationLengthColengthBound
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AugmentationLengthColengthBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:09:36.563901+00:00
-- url     : https://prove2.me/theorems/694114eb-49b0-4723-8812-9cc87d5e7616
-- title:
--   Augmentation Length Colength Bound
-- statement:
--   Definitions and structural lemmas for Augmentation Length Colength Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AugmentationLengthColengthBound.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_b1.hex_7c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CntCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix


