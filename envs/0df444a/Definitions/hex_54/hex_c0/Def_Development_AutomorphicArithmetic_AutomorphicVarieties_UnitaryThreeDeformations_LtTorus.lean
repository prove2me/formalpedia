-- Prove2me | Definitions.hex_54.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtTorus
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtTorus
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:17:33.865141+00:00
-- url     : https://prove2.me/theorems/54c0ebf9-20ee-5f46-a006-2b5f9ecae55a
-- title:
--   Lt Torus
-- statement:
--   Definitions and structural lemmas for Lt Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LtTorus.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_b8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtZhat
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia.LtTorus
variable {R : Type} [CommRing R] {D : Type} [Group D]
theorem sgn_tor (s : ℤˣ) (t : Rˣ) : sgnAct 3 R s (tor R t) = tor R t := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · rw [sgnAct_neg_one, theta_tor]
theorem comm_tor (t : Rˣ) (x : GG 3 R) (hx : x.mat.IsDiag) :
    GG.ofGL (tor R t) * x = x * GG.ofGL (tor R t) := by
  ext1
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      sgn_tor, map_one, MulAut.one_apply]
    apply Units.ext
    have h : (x.left : Matrix (Fin 3) (Fin 3) R) = diagonal (diag x.mat) := hx.diagonal_diag.symm
    rw [Units.val_mul, Units.val_mul, h, tor_val, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    ext i
    exact mul_comm _ _
  · simp
def tw (w : D →* GG 3 R) (hw : ∀ g, (w g).mat.IsDiag) (χ : D →* Rˣ) : D →* GG 3 R :=
  MonoidHom.mk' (fun g => w g * GG.ofGL (tor R (χ g))) (by
    intro a b
    simp only [map_mul, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, comm_tor _ _ (hw b)])
def dg (d : Fin 3 → Rˣ) : GL (Fin 3) R where
  val := Matrix.diagonal fun i => (d i : R)
  inv := Matrix.diagonal fun i => (((d i)⁻¹ : Rˣ) : R)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp only [Units.mul_inv]; exact Matrix.diagonal_one
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp only [Units.inv_mul]; exact Matrix.diagonal_one
theorem dg_val (d : Fin 3 → Rˣ) :
    (dg d : Matrix (Fin 3) (Fin 3) R) = Matrix.diagonal fun i => (d i : R) := rfl
theorem dg_inv (d : Fin 3 → Rˣ) : (dg d)⁻¹ = dg d⁻¹ := Units.ext rfl
theorem dg_mul (d e : Fin 3 → Rˣ) : dg d * dg e = dg (d * e) := by
  apply Units.ext
  rw [Units.val_mul, dg_val, dg_val, dg_val, diagonal_mul_diagonal]
  rfl
theorem theta_dg (d : Fin 3 → Rˣ) : theta (dg d) = dg fun a => (d a.rev)⁻¹ := by
  apply Units.ext
  rw [theta_val, dg_inv, dg_val, dg_val, diagonal_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jmat, Matrix.mul_apply, Fin.sum_univ_three, diagonal, Fin.rev]
theorem sgn_dg (U : Subgroup Rˣ) (s : ℤˣ) (d : Fin 3 → Rˣ) (hd : ∀ a, d a ∈ U) :
    ∃ e : Fin 3 → Rˣ, (∀ a, e a ∈ U) ∧ sgnAct 3 R s (dg d) = dg e := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨d, hd, by simp⟩
  · exact ⟨_, fun a => inv_mem (hd a.rev), by rw [sgnAct_neg_one, theta_dg]⟩
def dgSub (U : Subgroup Rˣ) : Subgroup (GG 3 R) where
  carrier := {x | ∃ d : Fin 3 → Rˣ, (∀ a, d a ∈ U) ∧ x.left = dg d}
  one_mem' := ⟨1, fun _ => one_mem _, Units.ext (by simp [dg_val])⟩
  mul_mem' := by
    rintro x y ⟨d, hd, hx⟩ ⟨d', hd', hy⟩
    obtain ⟨e, he, h⟩ := sgn_dg U x.right d' hd'
    exact ⟨d * e, fun a => mul_mem (hd a) (he a), by
      rw [SemidirectProduct.mul_left, hx, hy, h, dg_mul]⟩
  inv_mem' := by
    rintro x ⟨d, hd, hx⟩
    obtain ⟨e, he, h⟩ := sgn_dg U x.right⁻¹ d⁻¹ fun a => inv_mem (hd a)
    exact ⟨e, he, by rw [SemidirectProduct.inv_left, hx, dg_inv, h]⟩
end UpperTheory.V.UnitaryThreeInertia.LtTorus


