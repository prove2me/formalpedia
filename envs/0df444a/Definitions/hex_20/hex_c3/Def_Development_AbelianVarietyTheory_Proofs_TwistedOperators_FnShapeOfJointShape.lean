-- Prove2me | Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:25:25.55666+00:00
-- url     : https://prove2.me/theorems/20c3384b-dd3e-4b1e-bc30-26688625d52f
-- title:
--   Fn Shape Of Joint Shape
-- statement:
--   Definitions and structural lemmas for Fn Shape Of Joint Shape, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FnShapeOfJointShape.lean

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
namespace GlobalTheory.JointHarm.ListShape
def posFn (x : List ℤ) (i : ℕ) : ℕ := (x.getD i 0).toNat
def negFn (y : List ℤ) (i : ℕ) : ℕ := posFn (y.reverse.map fun v => -v) i
end GlobalTheory.JointHarm.ListShape
namespace GlobalTheory.JointHarm
end GlobalTheory.JointHarm


