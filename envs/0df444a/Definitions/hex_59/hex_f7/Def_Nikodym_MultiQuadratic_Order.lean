-- Prove2me | Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
-- name    : Nikodym_MultiQuadratic_Order
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:46:36.529617+00:00
-- url     : https://prove2.me/theorems/59f74ace-f2b8-540a-a5cb-7e302c54dd27
-- title:
--   Order
-- statement:
--   Definitions and structural lemmas for Order, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean

import Mathlib
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
namespace Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
def relIdeal (r : Fin m → ℕ) : Ideal (MvPolynomial (Fin m) ℤ) :=
  Ideal.span (Set.range fun j => X j ^ 2 - C (r j : ℤ))
abbrev Order (r : Fin m → ℕ) := MvPolynomial (Fin m) ℤ ⧸ relIdeal r
def mono (r : Fin m → ℕ) (S : Finset (Fin m)) : Order r :=
  Ideal.Quotient.mk _ (∏ j ∈ S, X j)
def gen (r : Fin m → ℕ) (j : Fin m) : Order r :=
  Ideal.Quotient.mk _ (X j)
lemma mk_C (r : Fin m → ℕ) (z : ℤ) :
    Ideal.Quotient.mk (relIdeal r) (C z) = z := by
  rw [← map_intCast (Ideal.Quotient.mk (relIdeal r))]
  rfl
@[simp]
lemma mono_empty (r : Fin m → ℕ) : mono r ∅ = 1 := by
  simp [mono]
lemma eval₂Hom_eq_zero_of_mem_relIdeal {R : Type*} [CommRing R] (r : Fin m → ℕ)
    (f : ℤ →+* R) (s : Fin m → R) (hs : ∀ j, s j ^ 2 = f (r j)) :
    ∀ p ∈ relIdeal r, eval₂Hom f s p = 0 := by
  intro p hp
  have hle : relIdeal r ≤ RingHom.ker (eval₂Hom f s) := by
    rw [relIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, hs]
  exact RingHom.mem_ker.mp (hle hp)
@[simp]
theorem gen_sq (r : Fin m → ℕ) (j : Fin m) : gen r j ^ 2 = (r j : Order r) := by
  refine eq_of_sub_eq_zero ?_
  have hr : (r j : Order r) = Ideal.Quotient.mk (relIdeal r) (C (r j : ℤ)) :=
    (mk_C r (r j)).symm
  simp only [gen, hr, ← map_pow, ← map_sub]
  exact (Ideal.Quotient.eq_zero_iff_mem).2 Ideal.mem_span_range_self
section Sign
def sgn (ε : Fin m → ℤˣ) (S : Finset (Fin m)) : ℤ :=
  ∏ j ∈ S, (ε j : ℤ)
@[simp]
theorem sgn_one (S : Finset (Fin m)) : sgn (1 : Fin m → ℤˣ) S = 1 := by
  simp [sgn]
end Sign
lemma units_mul_sqrt_sq (ε : ℤˣ) (n : ℕ) :
    (((ε : ℤ) : ℝ) * Real.sqrt n) ^ 2 = n := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg, sq, ← Int.cast_mul, Int.units_coe_mul_self,
    Int.cast_one, one_mul]
noncomputable def emb (r : Fin m → ℕ) (ε : Fin m → ℤˣ) : Order r →+* ℝ :=
  Ideal.Quotient.lift _ (eval₂Hom (Int.castRingHom ℝ)
      fun j => ((ε j : ℤ) : ℝ) * Real.sqrt (r j))
    (eval₂Hom_eq_zero_of_mem_relIdeal r (Int.castRingHom ℝ) _
      fun j => by simpa using units_mul_sqrt_sq (ε j) (r j))
@[simp]
theorem emb_intCast (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (z : ℤ) : emb r ε z = z :=
  map_intCast _ _
@[simp]
theorem emb_gen (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (j : Fin m) :
    emb r ε (gen r j) = (ε j : ℤ) * Real.sqrt (r j) := by
  simp [emb, gen]
lemma units_mul_gen_sq (r : Fin m → ℕ) (ε : ℤˣ) (j : Fin m) :
    (((ε : ℤ) : Order r) * gen r j) ^ 2 = (r j : Order r) := by
  rw [mul_pow, gen_sq]
  have : ((ε : ℤ) : Order r) ^ 2 = 1 := by
    rw [← Int.cast_pow, sq, Int.units_coe_mul_self, Int.cast_one]
  rw [this, one_mul]
def conj (r : Fin m → ℕ) (ε : Fin m → ℤˣ) : Order r →+* Order r :=
  Ideal.Quotient.lift _
    (eval₂Hom ((Ideal.Quotient.mk (relIdeal r)).comp C)
      fun j => ((ε j : ℤ) : Order r) * gen r j)
    (eval₂Hom_eq_zero_of_mem_relIdeal r ((Ideal.Quotient.mk (relIdeal r)).comp C) _
      fun j => by
        simpa [RingHom.comp_apply, mk_C, Int.cast_natCast] using units_mul_gen_sq r (ε j) j)
end
end Nikodym.MultiQuad


