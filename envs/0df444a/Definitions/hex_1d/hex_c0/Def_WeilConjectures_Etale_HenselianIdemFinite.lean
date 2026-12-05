-- Prove2me | Definitions.hex_1d.hex_c0.Def_WeilConjectures_Etale_HenselianIdemFinite
-- name    : WeilConjectures_Etale_HenselianIdemFinite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:48:44.509651+00:00
-- url     : https://prove2.me/theorems/1dc01188-4360-5db5-8ea8-c64c17dc22d0
-- title:
--   Elementary facts for lifting idempotents along $B\to B/IB$
-- statement:
--   Let $A$ be a ring and $I$ an ideal.
--   - For an $A$-algebra $C$, $x\in C$ maps to $0$ in $A/I\otimes_AC$ if and only if $x\in IC$ (`mem_map_of_includeRight_eq_zero`, `includeRight_eq_zero_of_mem`).
--   - For $A\to B$ integral, $I$ in the Jacobson radical of $A$ implies $IB$ in the Jacobson radical of $B$.
--   - A Bézout identity $a\,X^{m+1}+b\,(X-1)^{m+1}=1$ evaluates on an idempotent $\bar e$ to $\bar e$ (`aeval_eq_of_bezout`).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_26.hex_99.Def_WeilConjectures_Etale_HenselianIdemFree
import Definitions.hex_68.hex_01.Def_WeilConjectures_Etale_HenselianPair

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Elementary facts for lifting idempotents along $B\to B/IB$ -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v

variable {A : Type u} [CommRing A]

section Free

variable {C : Type u} [CommRing C] [Algebra A C] {ι : Type} [Fintype ι]

lemma mem_map_of_includeRight_eq_zero (I : Ideal A) {x : C}
    (hx : (Algebra.TensorProduct.includeRight : C →ₐ[A] (A ⧸ I) ⊗[A] C) x = 0) :
    x ∈ I.map (algebraMap A C) := by
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot C I).toRingEquiv.trans
    (Algebra.TensorProduct.comm A C (A ⧸ I)).toRingEquiv
  have h : e (Ideal.Quotient.mk _ x) = 0 := by
    change Algebra.TensorProduct.comm A C (A ⧸ I) (x ⊗ₜ 1) = 0
    rw [Algebra.TensorProduct.comm_tmul]
    exact hx
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem] at h
  exact h

lemma includeRight_eq_zero_of_mem (I : Ideal A) {x : C} (hx : x ∈ I.map (algebraMap A C)) :
    (Algebra.TensorProduct.includeRight : C →ₐ[A] (A ⧸ I) ⊗[A] C) x = 0 := by
  have hle : I.map (algebraMap A C) ≤
      RingHom.ker (Algebra.TensorProduct.includeRight : C →ₐ[A] (A ⧸ I) ⊗[A] C).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro i hi
    change Algebra.TensorProduct.includeRight (algebraMap A C i) = 0
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A (A ⧸ I) ((A ⧸ I) ⊗[A] C),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hi, map_zero]
  exact hle hx

end Free

variable {B : Type v} [CommRing B] [Algebra A B]

lemma map_le_jacobson_of_isIntegral [Algebra.IsIntegral A B] {I : Ideal A}
    (hI : I ≤ Ideal.jacobson ⊥) : I.map (algebraMap A B) ≤ Ideal.jacobson ⊥ := by
  rw [Ideal.map_le_iff_le_comap]
  intro i hi
  rw [Ideal.mem_comap, Ideal.jacobson, Ideal.mem_sInf]
  rintro M ⟨-, hM⟩
  have hc := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) M
  exact (hI.trans (sInf_le ⟨bot_le, hc⟩)) hi

lemma aeval_eq_of_bezout {R : Type*} [CommRing R] [Algebra A R] {ē : R}
    (hē : IsIdempotentElem ē) (m : ℕ) (a b : A[X])
    (hab : a * X ^ (m + 1) + b * (X - 1) ^ (m + 1) = 1) :
    aeval ē (a * X ^ (m + 1)) = ē := by
  have h1 := congrArg (aeval ē) hab
  simp only [map_add, map_mul, map_pow, aeval_X, map_sub, map_one] at h1
  have hp : ē ^ (m + 1) = ē := hē.pow_succ_eq m
  have hq : (ē - 1) ^ (m + 1) = (-1) ^ (m + 1) * (1 - ē) := by
    have := hē.one_sub.pow_succ_eq m
    rw [show ē - 1 = (-1) * (1 - ē) by ring, mul_pow, this]
  rw [hp, hq] at h1
  have h2 : ē * (1 - ē) = 0 := by rw [mul_sub, mul_one, hē.eq, sub_self]
  rw [map_mul, map_pow, aeval_X, hp]
  have h3 : ē * ē = ē := hē.eq
  have := congrArg (· * ē) h1
  linear_combination this + (aeval ē b * (-1) ^ (m + 1)) * h2 -
    (aeval ē a + 2 * aeval ē b * (-1) ^ m) * h3

end WeilConjectures.Etale.HenselPair


