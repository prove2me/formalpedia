-- Prove2me | solution 2 for GroundTheory.Automorphic.coe_polarExpHomeomorphReal_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:08:04.017515+00:00
-- url     : https://prove2.me/submissions/41c2832a-b6c8-4e03-a1f6-06b32ae8cfa6

import Mathlib
import Definitions.hex_98.hex_5a.Def_GroundTheory_AutomorphicForms_RealGroupsLie
import Definitions.hex_6d.hex_51.Def_GroundTheory_AutomorphicForms_RealGroupsPolar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
theorem solution
    (kX : unitaryGroup n ℝ × {X : Matrix n n ℝ // X.IsHermitian}) :
    ((polarExpHomeomorphReal kX : GL n ℝ) : Matrix n n ℝ) = kX.1 * NormedSpace.exp kX.2.1 := by 
  rfl
