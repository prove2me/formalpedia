-- Prove2me | Definitions.hex_af.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothFunAndRightDerivEqLeftInvariantVectorFieStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothFunAndRightDerivEqLeftInvariantVectorFieStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T01:03:38.692477+00:00
-- url     : https://prove2.me/theorems/afb8f5d9-feed-549e-8282-68b533f60ade
-- title:
--   Is Smooth Fun And Right Deriv Eq Left Invariant Vector Fie Statement
-- statement:
--   Definitions and structural lemmas for Is Smooth Fun And Right Deriv Eq Left Invariant Vector Fie Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothFunAndRightDerivEqLeftInvariantVectorFieStatement.lean

import Mathlib
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothFunAndRightDerivEqLeftInvariantVectorField
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic GlobalTheory.HCAlpha
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


