-- Prove2me | Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:29:16.867403+00:00
-- url     : https://prove2.me/theorems/84570402-3595-4cc9-b656-4de24b14b18f
-- title:
--   Th Monoid First Component
-- statement:
--   Definitions and structural lemmas for Th Monoid First Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ThMonoidFirstComponent.lean

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
section Alg
variable {A U : Type} [CommGroup A] [CommGroup U]
variable (A U) in

@[ext] structure Th where

  x : A

  f : A → U
instance : Monoid (Th A U) where
  mul g h := ⟨g.x * h.x, fun y => g.f y * h.f (y * g.x)⟩
  one := ⟨1, fun _ => 1⟩
  mul_assoc g h k := Th.ext (_root_.mul_assoc _ _ _) (funext fun y => by
    show g.f y * h.f (y * g.x) * k.f (y * (g.x * h.x)) = g.f y * (h.f (y * g.x) * k.f (y * g.x * h.x))
    rw [_root_.mul_assoc, _root_.mul_assoc y])
  one_mul g := Th.ext (_root_.one_mul _) (funext fun y => by show 1 * g.f (y * 1) = _; rw [_root_.one_mul, _root_.mul_one])
  mul_one g := Th.ext (_root_.mul_one _) (funext fun y => _root_.mul_one _)
theorem Th.adapted_frame_mul_vecMulVec (g h : Th A U) : (g * h).x = g.x * h.x := rfl
theorem Th.mul_f (g h : Th A U) (y : A) : (g * h).f y = g.f y * h.f (y * g.x) := rfl
theorem Th.theta_pow_x (g : Th A U) (n : ℕ) : (g ^ n).x = g.x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, Th.adapted_frame_mul_vecMulVec, ih]
structure Th.Sym (ν : A → U) (N : ℕ) (g : Th A U) : Prop where
  pow : g ^ N = 1
  sym : ∀ y, g.f (y * g.x⁻¹) * ν y * g.f y⁻¹ = ν (y * g.x⁻¹)
variable {ν ν' : A → U} {N : ℕ} {g h : Th A U}
def Th.pull (f : A →* A) (δ : A → U) (x : A) (g : Th A U) : Th A U := ⟨x, fun y => δ y * g.f (f y) * (δ (y * x))⁻¹⟩
theorem Th.Sym.pull (s : g.Sym ν N) (f : A →* A) (δ : A → U) {x : A} (hx : f x = g.x) (hN : x ^ N = 1) {κ : U}
    (hν : ∀ y, ν' y = κ * (δ y * (δ y⁻¹)⁻¹ * ν (f y))) : (g.pull f δ x).Sym ν' N := by
  have tel : ∀ n y, ((g.pull f δ x) ^ n).f y = δ y * (g ^ n).f (f y) * (δ (y * x ^ n))⁻¹ := fun n y => by
    induction n with
    | zero => rw [pow_zero, pow_zero, pow_zero, _root_.mul_one]; show 1 = δ y * 1 * _; simp
    | succ n ih =>
      rw [pow_succ, pow_succ g, Th.mul_f, Th.mul_f, ih, Th.theta_pow_x, Th.theta_pow_x, pow_succ, ← _root_.mul_assoc y, ← hx, ← map_pow,
        ← map_mul]
      apply Additive.ofMul.injective
      simp only [Th.pull, ofMul_mul, ofMul_inv]
      abel
  refine ⟨Th.ext ((Th.theta_pow_x _ _).trans hN) (funext fun y => ?_), fun y => ?_⟩
  · rw [tel, s.pow, hN, _root_.mul_one]; show δ y * 1 * _ = 1; simp
  · have a := congrArg Additive.ofMul (s.sym (f y))
    have e₂ : (y * x⁻¹)⁻¹ = y⁻¹ * x := by rw [mul_inv, inv_inv]
    apply Additive.ofMul.injective
    simp only [Th.pull, hν, e₂, inv_mul_cancel_right, map_mul, map_inv, hx, ofMul_mul, ofMul_inv] at a ⊢
    linear_combination (norm := abel) a
end Alg
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} {T T' : Over S} (σ : T' ⟶ T) (z : T'.left)
  (J : (T'.left ⟶ A.left) → L.L.ι)
def IsGeo (k : ℕ) (x : T ⟶ A) (g : Th (T' ⟶ A) (T'.left.presheaf.stalk z)ˣ) : Prop :=
  g.x = σ ≫ x ∧ ∃ (K : Type) (_ : Fintype K) (φ : K → ((T ⊗ A).left ⟶ A.left)) (ε : K → ℤ) (u : LB.Gen (LB.LinComb L.L φ ε)),
    u.IsGen ∧ (∀ (U : Type) [CommGroup U] (h : ((T ⊗ A).left ⟶ A.left) → U), ∏ i, h (φ i) ^ ε i =
      h (snd T A).left ^ k * (h ((fst T A ≫ x) * snd T A).left ^ k)⁻¹) ∧ ∀ y, val u (lift σ y).left z J = g.f y
variable {σ z J} (hJ : Good L.L z J) {k : ℕ} {x x' : T ⟶ A} {g g' : Th (T' ⟶ A) (T'.left.presheaf.stalk z)ˣ}
include hJ
end ReciprocityTheory.ChartRestriction.G.Geo.Tor


