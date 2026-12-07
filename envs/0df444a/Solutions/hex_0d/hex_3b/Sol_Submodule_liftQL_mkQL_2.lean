-- Prove2me | solution 2 for Submodule.liftQL_mkQL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:53.988027+00:00
-- url     : https://prove2.me/submissions/56bfeb0f-1212-499f-bdca-c213fb6e6681

module
public import Definitions.hex_0d.hex_9c.Def_SNumbers_Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Definitions.hex_68.hex_f7.Def_SNumbers_QuotientMapNorms
set_option autoImplicit true
@[expose] public section
public section
open Submodule
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {Y Z : Type*}
variable [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
theorem solution (V : Submodule 𝕜 Y) (f : Y →L[𝕜] Z)
    (h : V ≤ LinearMap.ker (f : Y →ₗ[𝕜] Z)) (y : Y) :
    V.liftQL f h (V.mkQL y) = f y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
