-- Prove2me | Definitions.hex_9c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsRestrictionSmoothRightDerivEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsRestrictionSmoothRightDerivEqStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T00:55:52.025717+00:00
-- url     : https://prove2.me/theorems/9c418a99-f0cd-5f33-808e-c8e0181efabf
-- title:
--   Real Points Restriction Smooth Right Deriv Eq Statement
-- statement:
--   Definitions and structural lemmas for Real Points Restriction Smooth Right Deriv Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealPointsRestrictionSmoothRightDerivEqStatement.lean

import Mathlib
import Definitions.hex_e0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsRestrictionSmoothRightDerivEq
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


