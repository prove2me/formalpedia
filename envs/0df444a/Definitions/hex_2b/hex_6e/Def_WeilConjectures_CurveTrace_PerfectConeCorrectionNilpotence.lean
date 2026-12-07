-- Prove2me | Definitions.hex_2b.hex_6e.Def_WeilConjectures_CurveTrace_PerfectConeCorrectionNilpotence
-- name    : WeilConjectures_CurveTrace_PerfectConeCorrectionNilpotence
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:39.662101+00:00
-- url     : https://prove2.me/theorems/2b6e140a-e681-545e-b798-700b579012ae
-- title:
--   Endomorphisms of distinguished triangles vanishing on two vertices, and square-zero corrections of inverses
-- statement:
--   Let $T$ be a distinguished triangle in a pretriangulated category.
--   - If $a,b$ are endomorphisms of $T$ with $a_2=0$ and $b_1=0$, then $b_3a_3=0$; in particular an endomorphism vanishing on the first two vertices has square zero on the third.
--   - If $u:T\to U$, $v:U\to T$ satisfy $v_1u_1=1$ and $v_2u_2=1$, then $e=v_3u_3-1$ satisfies $e^2=0$.
--   - In a preadditive category, if $x:P\to Q$, $y:Q\to P$ and $(xy-1)^2=0$, then $y(2-xy)$ is a right inverse of $x$, equal to $x^{-1}$ when $x$ is invertible.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Tactic.NoncommRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Endomorphisms of distinguished triangles vanishing on two vertices, and square-zero corrections of inverses -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Triangle
variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  (T : Triangle C) (hT : T ∈ distTriang C)

include hT in

theorem triangle_third_comp_of_outer_zero (a b : End T)
    (ha : a.hom₂ = 0) (hb : b.hom₁ = 0) : b.hom₃ ≫ a.hom₃ = 0 := by
  have h₂ : T.mor₂ ≫ a.hom₃ = 0 := by rw [a.comm₂, ha, zero_comp]
  have h₁ : b.hom₃ ≫ T.mor₃ = 0 := by rw [← b.comm₃, hb]; simp
  obtain ⟨s, hs⟩ := T.yoneda_exact₃ hT a.hom₃ h₂
  rw [hs, ← Category.assoc, h₁, zero_comp]

include hT in
theorem triangle_third_square_zero (a : End T) (h₁ : a.hom₁ = 0) (h₂ : a.hom₂ = 0) :
    a.hom₃ ≫ a.hom₃ = 0 :=
  triangle_third_comp_of_outer_zero T hT a a h₂ h₁

include hT in

theorem triangle_third_deviation_square_zero {U : Triangle C}
    (u : T ⟶ U) (v : U ⟶ T)
    (h₁ : u.hom₁ ≫ v.hom₁ = 𝟙 T.obj₁) (h₂ : u.hom₂ ≫ v.hom₂ = 𝟙 T.obj₂) :
    (u.hom₃ ≫ v.hom₃ - 𝟙 T.obj₃) ≫ (u.hom₃ ≫ v.hom₃ - 𝟙 T.obj₃) = 0 := by
  apply triangle_third_square_zero T hT (u ≫ v - 𝟙 T)
  · change u.hom₁ ≫ v.hom₁ - 𝟙 T.obj₁ = 0
    rw [h₁, sub_self]
  · change u.hom₂ ≫ v.hom₂ - 𝟙 T.obj₂ = 0
    rw [h₂, sub_self]
end Triangle

section Inverse
variable {C : Type*} [Category* C] [Preadditive C] {P Q : C}
  (x : P ⟶ Q) (y : Q ⟶ P)
  (h : (x ≫ y - 𝟙 P) ≫ (x ≫ y - 𝟙 P) = 0)

include h in

theorem square_zero_deviation_corrects_inverse :
    x ≫ (y ≫ (𝟙 P + 𝟙 P - x ≫ y)) = 𝟙 P := by
  let z : End P := End.of (x ≫ y)
  have hz : (z - 1) * (z - 1) = 0 := by
    simpa only [z, End.mul_def, End.one_def] using h
  have hp : (1 + 1 - z) * z = 1 - (z - 1) * (z - 1) := by noncomm_ring
  rw [hz, sub_zero] at hp
  simpa only [z, End.mul_def, End.one_def, Category.assoc] using hp

include h in
theorem square_zero_deviation_corrected_inverse_eq [IsIso x] :
    y ≫ (𝟙 P + 𝟙 P - x ≫ y) = inv x := by
  apply (cancel_epi x).1
  rw [square_zero_deviation_corrects_inverse x y h, IsIso.hom_inv_id]
end Inverse
end WeilConjectures.CurveTrace


