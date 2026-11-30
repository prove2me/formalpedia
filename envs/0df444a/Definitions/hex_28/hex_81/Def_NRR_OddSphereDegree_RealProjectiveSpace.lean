-- Prove2me | Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
-- name    : NRR_OddSphereDegree_RealProjectiveSpace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T09:04:40.151074+00:00
-- url     : https://prove2.me/theorems/2881e8cb-726f-5d49-9f61-4a713021433b
-- title:
--   Real Projective Space
-- statement:
--   Definitions and structural lemmas for Real Projective Space, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal


set_option autoImplicit true
noncomputable section
namespace SphereOddDegree
def AntipodalRel {n : ℕ} (x y : Sphere n) : Prop :=
  x = y ∨ x = -y
instance AntipodalSetoid (n : ℕ) : Setoid (Sphere n) where
  r := AntipodalRel
  iseqv := by
    refine ⟨?refl, ?symm, ?trans⟩
    · intro x
      left
      rfl
    · intro x y hxy
      rcases hxy with hxy | hxy
      · left
        exact hxy.symm
      · right
        calc
          y = -(-y) := by simp
          _ = -x := by rw [← hxy]
    · intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · left
        exact hxy.trans hyz
      · right
        exact hxy.trans hyz
      · right
        calc
          x = -y := hxy
          _ = -z := by rw [hyz]
      · left
        calc
          x = -y := hxy
          _ = -(-z) := by rw [hyz]
          _ = z := by simp
abbrev RP (n : ℕ) : Type :=
  Quotient (AntipodalSetoid n)
def proj (n : ℕ) : C(Sphere n, RP n) where
  toFun := Quotient.mk'
  continuous_toFun := continuous_quotient_mk'
theorem antipodalRel_map_of_isOdd
  {n : ℕ}
  {f : C(Sphere n, Sphere n)}
  (hf : IsOddMap f)
  {x y : Sphere n}
  (hxy : AntipodalRel x y) :
  AntipodalRel (f x) (f y) := by
  rcases hxy with hxy | hxy
  · left
    exact congrArg f hxy
  · right
    calc
      f x = f (-y) := by rw [hxy]
      _ = -f y := hf y
def inducedOnRP
  {n : ℕ}
  (f : C(Sphere n, Sphere n))
  (hf : IsOddMap f) :
  C(RP n, RP n) where
  toFun :=
    Quotient.lift
      (fun x : Sphere n => proj n (f x))
      (by
        intro x y hxy
        exact Quotient.sound (antipodalRel_map_of_isOdd hf hxy))
  continuous_toFun := by
    apply Continuous.quotient_lift
    exact (proj n).continuous.comp f.continuous
end SphereOddDegree


