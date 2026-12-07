-- Prove2me | solution 2 for GroundTheory.Arith.Toric.mem_dualMonoid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:26.269395+00:00
-- url     : https://prove2.me/submissions/74f1aa31-318a-4f4b-8c09-e125cdab306a

import Mathlib
import Definitions.hex_15.hex_03.Def_GroundTheory_ArithmeticGeometry_ToricVarieties_ExistsDualNegOfNotMemHullFinset
import Definitions.hex_b1.hex_6f.Def_GroundTheory_ArithmeticGeometry_ToricVarieties_Lattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Toric
open Module PointedCone TensorProduct
variable {N : Type*} [AddCommGroup N]
theorem solution {σ : PointedCone ℝ (ℝ ⊗[ℤ] N)} {m : Dual ℤ N} :
    m ∈ dualMonoid σ ↔ ∀ x ∈ σ, 0 ≤ toRealDual N m x := by 
  exact Iff.rfl
