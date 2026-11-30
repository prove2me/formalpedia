-- Prove2me | Definitions.hex_04.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumVanishesOfParabolicSums
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumVanishesOfParabolicSums
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:26:36.947156+00:00
-- url     : https://prove2.me/theorems/049a7790-aa16-5ba5-98b9-a6a8a4071cd0
-- title:
--   Orbit Sum Vanishes Of Parabolic Sums
-- statement:
--   Definitions and structural lemmas for Orbit Sum Vanishes Of Parabolic Sums, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumVanishesOfParabolicSums.lean

import Mathlib
import Definitions.hex_50.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelUniformisedGeometricFree
import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical


