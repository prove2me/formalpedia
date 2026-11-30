-- Prove2me | Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
-- name    : NRR_OddSphereDegree_Antipodal
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:30:16.142912+00:00
-- url     : https://prove2.me/theorems/e14e5ba3-5c28-4b70-95c3-5b788d97d13f
-- title:
--   Antipodal
-- statement:
--   Definitions and structural lemmas for Antipodal, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
set_option autoImplicit true
noncomputable section
namespace SphereOddDegree
def antipodal (n : ℕ) : C(Sphere n, Sphere n) where
  toFun := fun x => -x
  continuous_toFun := continuous_neg
@[simp]
theorem antipodal_apply {n : ℕ} (x : Sphere n) :
    antipodal n x = -x :=
  rfl
theorem antipodal_involutive (n : ℕ) :
    Function.Involutive (antipodal n : Sphere n → Sphere n) := by
  intro x
  simp [antipodal]
def antipodalHomeomorph (n : ℕ) : Sphere n ≃ₜ Sphere n where
  toFun := antipodal n
  invFun := antipodal n
  left_inv := antipodal_involutive n
  right_inv := antipodal_involutive n
  continuous_toFun := (antipodal n).continuous
  continuous_invFun := (antipodal n).continuous
theorem IsOddMap.comp
  {n : ℕ}
  {f g : C(Sphere n, Sphere n)}
  (hg : IsOddMap g)
  (hf : IsOddMap f) :
    IsOddMap (g.comp f) := by
  intro x
  change g (f (-x)) = -g (f x)
  rw [hf x]
  exact hg (f x)
end SphereOddDegree


