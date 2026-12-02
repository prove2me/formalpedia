-- Prove2me | Definitions.hex_64.hex_16.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderBasisColength
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderBasisColength
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:25:22.572493+00:00
-- url     : https://prove2.me/theorems/6416127a-91c2-5b1f-80f8-c547b0e584c0
-- title:
--   Stable Hopf Order Basis Colength
-- statement:
--   Definitions and structural lemmas for Stable Hopf Order Basis Colength, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/StableHopfOrderBasisColength.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_b2.hex_e7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdFlagFin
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


