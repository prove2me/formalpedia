-- Prove2me | Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
-- name    : PeterfalviProblem_SL2Example
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:30:19.786458+00:00
-- url     : https://prove2.me/theorems/e4b545e1-21a1-5106-a560-a8df3fe8f4b5
-- title:
--   SL2 Example
-- statement:
--   Definitions and structural lemmas for SL2 Example, from Yawara Ishida (yawara/peterfalvi-problem; see pinned Apache-2.0 LICENSE and source headers)'s pinned Resolution of Péterfalvi problem for p = 3 and SL(2, 2^q) witness for p = 2 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply


set_option autoImplicit false
namespace PeterfalviProblem
open Matrix
open scoped Pointwise
namespace SL2
variable {F : Type*} [Field F]
def upper (a : F) : SpecialLinearGroup (Fin 2) F := ⟨!![1, a; 0, 1], by simp⟩
def torus (u : Fˣ) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![(u : F), 0; 0, ((u⁻¹ : Fˣ) : F)], by simp⟩
@[simp] theorem coe_upper (a : F) :
    (upper a : Matrix (Fin 2) (Fin 2) F) = !![1, a; 0, 1] := rfl
@[simp] theorem coe_torus (u : Fˣ) :
    (torus u : Matrix (Fin 2) (Fin 2) F) = !![(u : F), 0; 0, ((u⁻¹ : Fˣ) : F)] := rfl
theorem upper_mul_upper (a b : F) : upper a * upper b = upper (a + b) := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_upper, coe_upper, coe_upper, Matrix.mul_fin_two]
  norm_num [add_comm]
theorem upper_zero : upper (0 : F) = 1 := by
  apply Subtype.ext
  rw [coe_upper, SpecialLinearGroup.coe_one, Matrix.one_fin_two]
def upperHom : Multiplicative F →* SpecialLinearGroup (Fin 2) F where
  toFun a := upper a.toAdd
  map_one' := upper_zero
  map_mul' _ _ := (upper_mul_upper _ _).symm
@[simp] theorem upperHom_apply (a : Multiplicative F) : upperHom a = upper a.toAdd := rfl
theorem torus_mul_torus (u v : Fˣ) : torus u * torus v = torus (u * v) := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_torus, coe_torus, coe_torus, Matrix.mul_fin_two]
  simp [Units.val_inv_eq_inv_val, mul_comm]
theorem torus_one : torus (1 : Fˣ) = 1 := by
  apply Subtype.ext
  rw [coe_torus, SpecialLinearGroup.coe_one, Matrix.one_fin_two]
  simp
def torusHom : Fˣ →* SpecialLinearGroup (Fin 2) F where
  toFun := torus
  map_one' := torus_one
  map_mul' u v := (torus_mul_torus u v).symm
@[simp] theorem torusHom_apply (u : Fˣ) : torusHom u = torus u := rfl
theorem torus_inv (u : Fˣ) : (torus u)⁻¹ = torus u⁻¹ := (map_inv torusHom u).symm
theorem torus_mul_upper_mul_torus_inv (u : Fˣ) (a : F) :
    torus u * upper a * (torus u)⁻¹ = upper ((u : F) * (u : F) * a) := by
  apply Subtype.ext
  rw [torus_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_torus, coe_upper,
    coe_torus, Matrix.mul_fin_two, Matrix.mul_fin_two, coe_upper]
  simp only [Units.val_inv_eq_inv_val, inv_inv, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  rw [mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero,
    show (u : F) * a * (u : F) = (u : F) * (u : F) * a by ring]
section CharTwo
variable [CharP F 2]
def elemY : SpecialLinearGroup (Fin 2) F := ⟨!![0, 1; 1, 1], by simp [CharTwo.neg_eq]⟩
def elemW : SpecialLinearGroup (Fin 2) F := ⟨!![0, 1; 1, 0], by simp [CharTwo.neg_eq]⟩
@[simp] theorem coe_elemY :
    ((elemY : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![0, 1; 1, 1] := rfl
@[simp] theorem coe_elemW :
    ((elemW : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![0, 1; 1, 0] := rfl
end CharTwo
end SL2
section Model
variable (q : ℕ)
noncomputable def sqrtHom : (GaloisField 2 q)ˣ →* (GaloisField 2 q)ˣ :=
  powMonoidHom (2 ^ (q - 1))
@[simp] theorem sqrtHom_apply (u : (GaloisField 2 q)ˣ) :
    sqrtHom q u = u ^ (2 ^ (q - 1)) := rfl
theorem sqrtHom_sq (hq : q ≠ 0) (u : (GaloisField 2 q)ˣ) :
    sqrtHom q u * sqrtHom q u = u := by
  have : Fintype (GaloisField 2 q) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 q) = 2 ^ q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 q hq
  have hpow : (2 : ℕ) ^ (q - 1) * 2 = 2 ^ q := by
    rw [← pow_succ]
    congr 1
    omega
  refine Units.ext ?_
  rw [Units.val_mul, sqrtHom_apply, Units.val_pow_eq_pow_val, ← pow_add,
    show 2 ^ (q - 1) + 2 ^ (q - 1) = 2 ^ (q - 1) * 2 by ring, hpow, ← hcard]
  exact FiniteField.pow_card _
theorem sqrtHom_val_mul_val (hq : q ≠ 0) (u : (GaloisField 2 q)ˣ) :
    ((sqrtHom q u : (GaloisField 2 q)ˣ) : GaloisField 2 q) *
        ((sqrtHom q u : (GaloisField 2 q)ˣ) : GaloisField 2 q) =
      (u : GaloisField 2 q) := by
  rw [← Units.val_mul, sqrtHom_sq q hq]
theorem sigmaSL2_compat (hq : q ≠ 0) (u : normOneUnits 2 q) :
    (SL2.upperHom : Multiplicative (GaloisField 2 q) →* _).comp
        ((normOneMulAction 2 q u).toMonoidHom) =
      (MulAut.conj
          ((SL2.torusHom.comp
            ((sqrtHom q).comp (normOneUnits 2 q).subtype)) u)).toMonoidHom.comp
        SL2.upperHom := by
  refine MonoidHom.ext fun a => ?_
  have hsq := sqrtHom_val_mul_val q hq (u : (GaloisField 2 q)ˣ)
  have hact : ((normOneMulAction 2 q u) a).toAdd =
      ((u : (GaloisField 2 q)ˣ) : GaloisField 2 q) * a.toAdd :=
    normOneMulAction_apply 2 q u a.toAdd
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, SL2.upperHom_apply, SL2.torusHom_apply, Subgroup.coe_subtype]
  rw [SL2.torus_mul_upper_mul_torus_inv, hsq, hact]
noncomputable def sigmaSL2 (hq : q ≠ 0) :
    normOneFrobeniusGroup 2 q →* SpecialLinearGroup (Fin 2) (GaloisField 2 q) :=
  SemidirectProduct.lift SL2.upperHom
    (SL2.torusHom.comp ((sqrtHom q).comp (normOneUnits 2 q).subtype))
    (sigmaSL2_compat q hq)
end Model
end PeterfalviProblem


