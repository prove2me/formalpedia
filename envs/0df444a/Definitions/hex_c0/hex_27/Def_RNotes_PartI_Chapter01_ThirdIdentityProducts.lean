-- Prove2me | Definitions.hex_c0.hex_27.Def_RNotes_PartI_Chapter01_ThirdIdentityProducts
-- name    : RNotes_PartI_Chapter01_ThirdIdentityProducts
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:33:39.213973+00:00
-- url     : https://prove2.me/theorems/c027edb5-4be2-5f9b-b825-27cf0ef3b1b8
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.ThirdIdentityProducts
-- statement:
--   Support module `RNotes.PartI.Chapter01.ThirdIdentityProducts` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.ThirdIdentityProducts of the rnote repository at 163a232e.

import Definitions.hex_c8.hex_3c.Def_RNotes_PartI_Chapter01_ThirdIdentityAlgebra
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Analytic root-of-unity products for Part I, Entry 1.2.2

The finite orbit identity lifts to convergent q-Pochhammer products. Absolute
convergence is supplied by the open unit disk, including possible zero
factors; no infinite-product rearrangement is justified by totalized values.
-/

namespace RNotes.PartI.Chapter01.ThirdIdentityProducts

open RNotes
open scoped BigOperators

/-- Rotating the first q-Pochhammer parameter through a complete fifth-root
orbit raises both parameters to the fifth power. We commute the finite orbit
product with the convergent infinite product, then use the linear-factor
identity at each index. -/
theorem qpoch_fifth_orbit (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) :
    (∏ j ∈ Finset.range 5, qPochhammerInfinity (z^j*a) q) =
      qPochhammerInfinity (a^5) (q^5) := by
  unfold qPochhammerInfinity
  rw [← Multipliable.tprod_finsetProd
    (fun j (_ : j ∈ Finset.range 5) =>
      (qPochhammer_converges (z^j*a) q hq).multipliable)]
  apply tprod_congr
  intro n
  simp only [qPochhammerFactor]
  calc
    _ = ∏ j ∈ Finset.range 5, (1-z^j*(a*q^n)) := by
      apply Finset.prod_congr rfl
      intro j hj
      ring
    _ = 1-(a*q^n)^5 := ThirdIdentityAlgebra.primitive_fifth_linear_product z (a*q^n) hz
    _ = _ := by simp only [mul_pow, ← pow_mul]; rw [Nat.mul_comm n 5]

/-- Splitting an infinite q-Pochhammer product into its five residue classes
changes its base to `q^5`. This keeps all five factors separately, so the
identity remains valid even at zeros of a residue product. -/
theorem qpoch_five_dissection (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity a q =
      ∏ j : Fin 5, qPochhammerInfinity (a*q^j.val) (q^5) := by
  let e : ℕ ≃ Fin 5 × ℕ := (Nat.divModEquiv 5).trans (Equiv.prodComm _ _)
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hterm (j : Fin 5) (n : ℕ) :
      qPochhammerFactor a q (e.symm (j,n)) =
        qPochhammerFactor (a*q^j.val) (q^5) n := by
    change 1-a*q^(n*5+j.val) = 1-(a*q^j.val)*(q^5)^n
    simp only [pow_add, ← pow_mul]
    rw [Nat.mul_comm n 5]
    ring
  have hfull : Multipliable (fun p : Fin 5 × ℕ => qPochhammerFactor a q (e.symm p)) :=
    (e.symm.multipliable_iff (f := qPochhammerFactor a q)).mpr
      (qPochhammer_converges a q hq).multipliable
  have hfiber (j : Fin 5) : Multipliable (fun n : ℕ => qPochhammerFactor a q (e.symm (j,n))) := by
    simp_rw [hterm]
    exact (qPochhammer_converges (a*q^j.val) (q^5) hq5).multipliable
  rw [qPochhammerInfinity, ← e.symm.tprod_eq (qPochhammerFactor a q), hfull.tprod_prod' hfiber,
    tprod_fintype]
  apply Finset.prod_congr rfl
  intro j hj
  unfold qPochhammerInfinity
  exact tprod_congr (hterm j)


/-- For simultaneous root rotations of the parameter and base, split the
infinite index into five residue classes first. Each column then has a fixed
base `q^5`, and its rotating parameter is controlled by `k+l*t`. -/
theorem qpoch_mixed_rotation (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) (k l : ℕ) :
    (∏ j : Fin 5, qPochhammerInfinity (z^(j.val*k)*a) (z^(j.val*l)*q)) =
      ∏ t : Fin 5, ∏ j : Fin 5,
        qPochhammerInfinity ((z^(k+l*t.val))^j.val*(a*q^t.val)) (q^5) := by
  have hznorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by norm_num)
  have hbase (j : Fin 5) : (z^(j.val*l)*q)^5 = q^5 := by
    rw [mul_pow, ← pow_mul, show j.val*l*5 = 5*(j.val*l) by ring,
      pow_mul, hz.pow_eq_one]
    simp
  have hparam (j t : Fin 5) :
      z^(j.val*k)*a*(z^(j.val*l)*q)^t.val =
        (z^(k+l*t.val))^j.val*(a*q^t.val) := by
    simp only [mul_pow, ← pow_mul]
    rw [show (k+l*t.val)*j.val = j.val*k+(j.val*l)*t.val by ring, pow_add]
    ring
  calc
    _ = ∏ j : Fin 5, ∏ t : Fin 5,
        qPochhammerInfinity ((z^(k+l*t.val))^j.val*(a*q^t.val)) (q^5) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [qpoch_five_dissection _ _ (by simpa [norm_mul, norm_pow, hznorm] using hq)]
      apply Finset.prod_congr rfl
      intro t ht
      rw [hbase, hparam]
    _ = _ := Finset.prod_comm


/-- A root-power orbit is either the constant orbit, when `5` divides its
exponent, or a full primitive orbit. This dichotomy isolates exactly the
exceptional residue needed by the mixed product. -/
theorem qpoch_orbit_power (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) (k : ℕ) :
    (∏ j : Fin 5, qPochhammerInfinity ((z^k)^j.val*a) q) =
      if k % 5 = 0 then (qPochhammerInfinity a q)^5
        else qPochhammerInfinity (a^5) (q^5) := by
  by_cases hk : k % 5 = 0
  · rw [if_pos hk, pow_eq_pow_mod k hz.pow_eq_one, hk]
    simp
  · rw [if_neg hk, Fin.prod_univ_eq_prod_range
      (fun j => qPochhammerInfinity ((z^k)^j*a) q) 5]
    apply qpoch_fifth_orbit _ _ _ _ hq
    apply hz.pow_of_coprime
    apply Nat.Coprime.symm
    exact (Nat.prime_five.coprime_iff_not_dvd).mpr
      (fun h => hk (Nat.mod_eq_zero_of_dvd h))

/-- Evaluation of every column after the five-class dissection. The sole
exceptional residue gives an ordinary fifth power; the other columns give
q-Pochhammer products with base `q^25`. -/
theorem qpoch_mixed_evaluated (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) (k : ℕ) :
    (∏ j : Fin 5, qPochhammerInfinity (z^(j.val*k)*a) (z^(j.val*3)*q)) =
      ∏ t : Fin 5,
        if (k+3*t.val) % 5 = 0 then (qPochhammerInfinity (a*q^t.val) (q^5))^5
          else qPochhammerInfinity ((a*q^t.val)^5) ((q^5)^5) := by
  rw [qpoch_mixed_rotation z a q hz hq k 3]
  apply Finset.prod_congr rfl
  intro t ht
  apply qpoch_orbit_power _ _ _ hz
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)


/-- The parameter rotation of weight one has exceptional index `3`.
Multiplying back precisely that missing factor yields a denominator-free
identity, including every zero of that factor. -/
theorem qpoch_mixed_clear_one (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) :
    (∏ j : Fin 5, qPochhammerInfinity (z^(j.val*1)*a) (z^(j.val*3)*q)) *
      qPochhammerInfinity (a^5*q^15) (q^25) =
      qPochhammerInfinity (a^5) (q^5) *
        (qPochhammerInfinity (a*q^3) (q^5))^5 := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [qpoch_mixed_evaluated z a q hz hq 1,
    qpoch_five_dissection (a^5) (q^5) hq5]
  simp only [Fin.prod_univ_succ]
  norm_num
  simp only [mul_pow, ← pow_mul]
  norm_num
  ring

/-- The parameter rotation of weight two has exceptional index `1`.
The proof keeps the missing factor rather than cancelling it, preserving
validity when the theta denominator later vanishes. -/
theorem qpoch_mixed_clear_two (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) :
    (∏ j : Fin 5, qPochhammerInfinity (z^(j.val*2)*a) (z^(j.val*3)*q)) *
      qPochhammerInfinity (a^5*q^5) (q^25) =
      qPochhammerInfinity (a^5) (q^5) *
        (qPochhammerInfinity (a*q) (q^5))^5 := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [qpoch_mixed_evaluated z a q hz hq 2,
    qpoch_five_dissection (a^5) (q^5) hq5]
  simp only [Fin.prod_univ_succ]
  norm_num
  simp only [mul_pow, ← pow_mul]
  norm_num
  ring

/-- The base-factor rotation has weight three and exceptional index `4`.
This is the third q-Pochhammer component of the theta product identity. -/
theorem qpoch_mixed_clear_three (z a q : ℂ) (hz : IsPrimitiveRoot z 5)
    (hq : ‖q‖ < 1) :
    (∏ j : Fin 5, qPochhammerInfinity (z^(j.val*3)*a) (z^(j.val*3)*q)) *
      qPochhammerInfinity (a^5*q^20) (q^25) =
      qPochhammerInfinity (a^5) (q^5) *
        (qPochhammerInfinity (a*q^4) (q^5))^5 := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [qpoch_mixed_evaluated z a q hz hq 3,
    qpoch_five_dissection (a^5) (q^5) hq5]
  simp only [Fin.prod_univ_succ]
  norm_num
  simp only [mul_pow, ← pow_mul]
  norm_num
  ring

end RNotes.PartI.Chapter01.ThirdIdentityProducts


