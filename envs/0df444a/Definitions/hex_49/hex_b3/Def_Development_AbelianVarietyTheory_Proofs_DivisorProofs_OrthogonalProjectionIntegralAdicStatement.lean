-- Prove2me | Definitions.hex_49.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalProjectionIntegralAdicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalProjectionIntegralAdicStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:00:52.370841+00:00
-- url     : https://prove2.me/theorems/49b33235-e2ab-568b-a68b-2a38e9ec54c3
-- title:
--   Orthogonal Projection Integral Adic Statement
-- statement:
--   Definitions and structural lemmas for Orthogonal Projection Integral Adic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthogonalProjectionIntegralAdicStatement.lean

import Mathlib
import Definitions.hex_14.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalProjectionIntegralAdic
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


