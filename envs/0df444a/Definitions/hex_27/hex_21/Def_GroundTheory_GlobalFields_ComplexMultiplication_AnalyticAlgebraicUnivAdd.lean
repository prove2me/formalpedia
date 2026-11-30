-- Prove2me | Definitions.hex_27.hex_21.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicUnivAdd
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicUnivAdd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:41:24.376668+00:00
-- url     : https://prove2.me/theorems/27215e60-f069-5322-821d-4405dd0fac81
-- title:
--   Analytic Algebraic Univ Add
-- statement:
--   Definitions and structural lemmas for Analytic Algebraic Univ Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicUnivAdd.lean

import Mathlib
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
noncomputable section
namespace GroundTheory.Global
universe u
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
end GroundTheory.Global


