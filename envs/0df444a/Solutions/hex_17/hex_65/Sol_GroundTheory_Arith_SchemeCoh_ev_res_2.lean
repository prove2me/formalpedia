-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.ev_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:19:12.592482+00:00
-- url     : https://prove2.me/submissions/850f1bff-b957-4ce5-8112-54120818c7b1

import Mathlib
import Definitions.hex_b3.hex_44.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ConsCompSuccAboveZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory Opposite TopologicalSpace
universe w u v
variable {X : TopCat.{u}} {ι : Type w}
variable (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (U : ι → Opens X)
variable (A : X → AddCommGrpCat.{u})
attribute [local semireducible] inter
theorem solution {V W : Opens X} (h : V ≤ W) (s : (discPresheaf A).obj (op W)) (x : X) (hx : x ∈ V) :
    ev A x hx (res (discPresheaf A) h s) = ev A x (h hx) s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
