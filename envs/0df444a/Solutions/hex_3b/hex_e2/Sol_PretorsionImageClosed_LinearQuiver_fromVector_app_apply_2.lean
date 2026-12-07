-- Prove2me | solution 2 for PretorsionImageClosed.LinearQuiver.fromVector_app_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:39:17.108478+00:00
-- url     : https://prove2.me/submissions/4df7bde4-6a34-429b-acd6-acb8503fb3da

module
public import Definitions.hex_37.hex_4a.Def_PretorsionImageClosed_Biproducts_Basic
public import Definitions.hex_ac.hex_21.Def_PretorsionImageClosed_LinearQuiver_Hom
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Definitions.hex_2b.hex_9e.Def_PretorsionImageClosed_LinearQuiver_Decomposition
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
open PretorsionImageClosed.LinearQuiver
universe u
variable {k : Type u} [Field k] {n : ℕ}
variable (X : Statement.LinRep k n) (i₀ : Fin n) (v : X.obj i₀)
variable {X i₀ v} (d : Fin n)
theorem solution (hd : ∀ j, d < j → vmap X i₀ v j = 0) (j : Fin n)
    (x : intervalSpace k i₀ d j) :
    ((fromVector d hd).app j).hom.hom x = (x : k) • vmap X i₀ v j := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
