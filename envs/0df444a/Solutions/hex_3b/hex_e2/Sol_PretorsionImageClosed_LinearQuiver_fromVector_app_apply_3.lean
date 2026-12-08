-- Prove2me | solution 3 for PretorsionImageClosed.LinearQuiver.fromVector_app_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:50:10.535479+00:00
-- url     : https://prove2.me/submissions/b70aebeb-c243-4db6-973a-6c4023a7598c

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold vmap; first | rfl | simp_all | ring | omega | grind | aesop)
