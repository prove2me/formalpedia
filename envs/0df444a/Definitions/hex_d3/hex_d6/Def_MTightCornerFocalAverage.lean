-- Prove2me | Definitions.hex_d3.hex_d6.Def_MTightCornerFocalAverage
-- name    : MTightCornerFocalAverage
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:23:35.089581+00:00
-- url     : https://prove2.me/theorems/d3d62b34-82c1-50d4-a685-935b73640632
-- title:
--   Matroid prophet module Submission.TightCorner.FocalAverage
-- statement:
--   Module `Submission.TightCorner.FocalAverage` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/FocalAverage.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod

/-! Focal conditioning for finite uniform laws, with a focal set that can depend
on an already frozen state. The proof never conditions on the group being listed:
empty/zero-payoff slices stay in the average, with their original weight. -/

namespace TightCorner
open scoped BigOperators

noncomputable def uniformAverage {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card A : ℝ)

theorem uniformAverage_congr_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : B → ℝ) : uniformAverage (f ∘ e) = uniformAverage f := by
  simp only [uniformAverage, Function.comp_apply, Fintype.card_congr e, e.sum_comp f]

theorem uniformAverage_mono {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : uniformAverage f ≤ uniformAverage g := by
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a))
  exact Nat.cast_nonneg _

theorem uniformAverage_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    uniformAverage (fun a => f a + g a) = uniformAverage f + uniformAverage g := by
  simp only [uniformAverage, Finset.sum_add_distrib, add_div]

theorem uniformAverage_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    uniformAverage (fun a => f a - g a) = uniformAverage f - uniformAverage g := by
  simp only [uniformAverage, Finset.sum_sub_distrib, sub_div]

theorem uniformAverage_mul_left {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    uniformAverage (fun a => c * f a) = c * uniformAverage f := by
  simp only [uniformAverage, ← Finset.mul_sum, ← mul_div_assoc]

theorem uniformAverage_div_const {A : Type*} [Fintype A] (f : A → ℝ) (c : ℝ) :
    uniformAverage (fun a => f a / c) = uniformAverage f / c := by
  simp only [uniformAverage, div_eq_mul_inv, ← Finset.sum_mul, mul_right_comm]

theorem uniformAverage_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    uniformAverage (fun _ : A => c) = c := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniformAverage, nsmul_eq_mul, hn]

theorem uniformAverage_prod_right {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → ℝ) :
    uniformAverage (fun z : A × B => f z.1 z.2) =
      uniformAverage (fun b => uniformAverage (fun a => f a b)) := by
  simp only [uniformAverage, Fintype.sum_prod_type_right', Fintype.card_prod, Nat.cast_mul,
    div_eq_mul_inv, mul_inv_rev, ← Finset.sum_mul]
  ac_rfl

theorem uniformAverage_prod_left {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → ℝ) :
    uniformAverage (fun z : A × B => f z.1 z.2) =
      uniformAverage (fun a => uniformAverage (fun b => f a b)) := by
  rw [← uniformAverage_prod_right (fun b a => f a b)]
  exact (uniformAverage_congr_equiv (Equiv.prodComm B A) (fun z => f z.1 z.2)).symm

theorem uniformAverage_prod_left' {A B : Type*} [Fintype A] [Fintype B]
    (f : A × B → ℝ) : uniformAverage f =
      uniformAverage (fun a => uniformAverage (fun b => f (a, b))) :=
  uniformAverage_prod_left (fun a b => f (a, b))

/-- Replace the focal coordinates by `Fin U.card`, preserving their intended
labels via the enumeration on `U` and leaving all complement labels untouched. -/
noncomputable def focalCoordinates {ι A : Type*} [DecidableEq ι] (U : Finset ι) :
    (ι → A) ≃ (Fin U.card → A) × ({i // i ∉ U} → A) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ => A)).trans
    (Equiv.prodCongr (Equiv.piCongrLeft' (fun _ => A) (Fintype.equivFinOfCardEq
      (Fintype.card_coe U))) (Equiv.refl _))

theorem focalCoordinates_outside {ι A : Type*} [DecidableEq ι] (U : Finset ι)
    (x : Fin U.card → A) (y : {i // i ∉ U} → A) (i : ι) (hi : i ∉ U) :
    (focalCoordinates U).symm (x, y) i = y ⟨i, hi⟩ := by
  simp [focalCoordinates, Equiv.piEquivPiSubtypeProd, hi]

theorem focalCoordinates_inside {ι A : Type*} [DecidableEq ι] (U : Finset ι)
    (x : Fin U.card → A) (y : {i // i ∉ U} → A) (i : ι) (hi : i ∈ U) :
    (focalCoordinates U).symm (x, y) i =
      x (Fintype.equivFinOfCardEq (Fintype.card_coe U) ⟨i, hi⟩) := by
  simp [focalCoordinates, Equiv.piEquivPiSubtypeProd, hi]

/-- Exact averaging over the complement, then over the focal block. -/
theorem uniformAverage_focal_slices {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (U : Finset ι) (f : (ι → A) → ℝ) : uniformAverage f =
      uniformAverage (fun o : {i // i ∉ U} → A =>
        uniformAverage (fun u : Fin U.card → A => f ((focalCoordinates U).symm (u, o)))) := by
  rw [← uniformAverage_prod_right (fun u o => f ((focalCoordinates U).symm (u, o)))]
  exact (uniformAverage_congr_equiv (focalCoordinates U).symm f).symm

/-- If the focal bound holds after freezing any outside block and any already
observed state, it holds in the full product with the observed state averaged.
In particular `U` can be a different true group for each observed state. -/
theorem uniformAverage_adaptive_focal_bound {ι A S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Fintype S]
    (U : S → Finset ι) (f : (ι → A) → S → ℝ) (bound : S → ℝ)
    (h : ∀ s (o : {i // i ∉ U s} → A),
      uniformAverage (fun u : Fin (U s).card → A =>
        f ((focalCoordinates (U s)).symm (u, o)) s) ≤ bound s) :
    uniformAverage (fun z : (ι → A) × S => f z.1 z.2) ≤ uniformAverage bound := by
  rw [uniformAverage_prod_right]
  apply uniformAverage_mono
  intro s
  rw [uniformAverage_focal_slices (U s)]
  calc
    _ ≤ uniformAverage (fun _ : {i // i ∉ U s} → A => bound s) := uniformAverage_mono (h s)
    _ = _ := uniformAverage_const _

end TightCorner


