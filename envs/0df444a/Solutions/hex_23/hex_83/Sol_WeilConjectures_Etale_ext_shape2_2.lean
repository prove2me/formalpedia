-- Prove2me | solution 2 for WeilConjectures.Etale.ext_shape2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:29:18.589198+00:00
-- url     : https://prove2.me/submissions/6617eaf1-995a-4651-82b1-6bc7deaede7c

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
theorem solution {C : Type*} [Category* C] [Abelian C] [HasExt.{u + 1} C] {A₁ A₂ A₃ B₁ B₂ B₃ : C}
    (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃) (y : Ext.{u + 1} A₃ B₁ 1) (f : B₁ ⟶ B₂) (g : B₂ ⟶ B₃) :
    ((Ext.mk₀ a).comp ((Ext.mk₀ b).comp (y.comp (Ext.mk₀ f) (add_zero 1)) (zero_add 1))
      (zero_add 1)).comp (Ext.mk₀ g) (add_zero 1) =
      ((Ext.mk₀ (a ≫ b)).comp y (zero_add 1)).comp (Ext.mk₀ (f ≫ g)) (add_zero 1) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
