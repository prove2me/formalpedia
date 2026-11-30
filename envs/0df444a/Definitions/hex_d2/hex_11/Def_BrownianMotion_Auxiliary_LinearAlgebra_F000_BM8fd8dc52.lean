-- Prove2me | Definitions.hex_d2.hex_11.Def_BrownianMotion_Auxiliary_LinearAlgebra_F000_BM8fd8dc52
-- name    : BrownianMotion_Auxiliary_LinearAlgebra_F000_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:57:24.860679+00:00
-- url     : https://prove2.me/theorems/d2118040-cce2-4b3f-b492-150c9a90f3f8
-- title:
--   BrownianMotion definitions: Linear Algebra
-- statement:
--   This module preserves the definitions and supporting declarations in the Linear Algebra development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LinearAlgebra.lean#L23-L31

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.PosDef


@[expose] public section

section mkContinuous₂

namespace LinearMap

variable {E F G 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (f : E →ₗ[𝕜] F →ₗ[𝕜] G)

/-- Given a bilinear map whose codomains are finite dimensional, outputs the continuous
version. -/
def mkContinuous₂OfFiniteDimensional : E →L[𝕜] F →L[𝕜] G :=
  letI g x : F →L[𝕜] G := (f x).toContinuousLinearMap
  letI h : E →ₗ[𝕜] F →L[𝕜] G :=
    { toFun := g
      map_add' x y := by ext z; simp [g]
      map_smul' m x := by ext y; simp [g] }
  h.toContinuousLinearMap
end LinearMap

end mkContinuous₂

section InnerProductSpace

open scoped InnerProductSpace

end InnerProductSpace


