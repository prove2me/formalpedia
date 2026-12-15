-- Prove2me | Definitions.hex_5e.hex_39.Def_NCTBatch039
-- name    : NCTBatch039
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:08:25.89648+00:00
-- url     : https://prove2.me/theorems/5e39725a-2883-5641-b3df-9dbf151e308f
-- title:
--   Polynomial certificates in characteristic two
-- statement:
--   The arithmetic of finite reduced rings and quadratic extensions provides the finite-field operations used in the test. Polynomial restrictions and certificates on the Boolean cube relate the formal coefficients to their evaluations.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/LowDegree/NormalBasis.lean
--   Companion modules in the same revision include MIPRE.Foundations.LowDegree.FiniteReducedComponents, MIPRE.Foundations.LowDegree.BinaryArtinSchreier, MIPRE.Foundations.LowDegree.BinaryCoprimeDegree, MIPRE.Foundations.LowDegree.FiniteVariables, MIPRE.Foundations.LowDegree.ZeroBasis.

import Mathlib.Tactic.Ring
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.Finite.Trace
import Definitions.hex_47.hex_74.Def_NCTBatch025
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_27.hex_af.Def_NCTBatch029

/- MIPRE.Foundations.LowDegree.FiniteReducedComponents -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-!
# Primitive components of a finite ring with bijective squaring

This supplies the algebraic justification for splitting the binary cyclic group
algebra by its fixed vectors. The computations need only multiplication and
linear algebra; the finite permutation argument below is a correctness proof,
not an enumeration performed by the algorithm.
-/

namespace MIPRE.LowDegree

variable {R : Type*} [CommRing R] [Finite R]

/-- Bijective squaring on a finite ring makes every element periodic under squaring. -/
theorem exists_pow_succ_eq_self_of_square_bijective
    (hsq : Function.Bijective (fun x : R => x * x)) (x : R) :
    ∃ n : ℕ, 0 < n ∧ x ^ (n + 1) = x := by
  classical
  let e : Equiv.Perm R := Equiv.ofBijective (fun x : R => x * x) hsq
  have ho : 0 < orderOf e := orderOf_pos e
  have hp : ((fun x : R => x * x)^[orderOf e]) x = x := by
    have hf : (e : R → R) = (fun x : R => x * x) := rfl
    have h := congrArg (fun f : Equiv.Perm R => f x) (pow_orderOf_eq_one e)
    simpa only [Equiv.Perm.coe_pow, Equiv.Perm.coe_one, Function.id_def, hf] using h
  have he (n : ℕ) : ((fun x : R => x * x)^[n]) x = x ^ (2 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, ← pow_two, ← pow_mul, pow_succ]
  rw [he] at hp
  refine ⟨2 ^ orderOf e - 1, ?_, ?_⟩
  · have htwo : 2 ≤ 2 ^ orderOf e := by
      exact Nat.le_pow ho
    omega
  · rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    exact hp

/-- A primitive nonzero idempotent sees every idempotent as either zero or itself. -/
def PrimitiveBinaryComponent (e : R) : Prop :=
  e ≠ 0 ∧ e * e = e ∧ ∀ u : R, u * u = u → e * u = 0 ∨ e * u = e

/-- Every nonzero element supported on a primitive component has an inverse in that component. -/
theorem PrimitiveBinaryComponent.exists_mul_eq
    (hsq : Function.Bijective (fun x : R => x * x)) {e : R}
    (he : PrimitiveBinaryComponent e) (x : R) (hx : x ≠ 0) (hex : e * x = x) :
    ∃ y : R, x * y = e := by
  obtain ⟨n, hn, hp⟩ := exists_pow_succ_eq_self_of_square_bijective hsq x
  have hid : x ^ n * x ^ n = x ^ n := by
    have h : x ^ (n + n) = x ^ n := by
      calc
        x ^ (n + n) = x ^ (n + 1) * x ^ (n - 1) := by
          rw [← pow_add]
          congr 1
          omega
        _ = x * x ^ (n - 1) := by rw [hp]
        _ = x ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
    simpa only [pow_add] using h
  have hne : x ^ n ≠ 0 := by
    intro hz
    rw [pow_succ, hz, zero_mul] at hp
    exact hx hp.symm
  have hepow : e * x ^ n = x ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ']
    calc
      e * (x * x ^ m) = (e * x) * x ^ m := (mul_assoc ..).symm
      _ = x * x ^ m := by rw [hex]
  have hu : x ^ n = e := by
    rcases he.2.2 (x ^ n) hid with h | h
    · exact (hne (hepow.symm.trans h)).elim
    · exact hepow.symm.trans h
  refine ⟨x ^ (n - 1), ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel hn, hu]

end MIPRE.LowDegree

end

/- MIPRE.Foundations.LowDegree.BinaryArtinSchreier -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/









section

/-!
# The characteristic-two Artin–Schreier tower step

The polynomial `X² + X + a` has no root exactly when its quadratic quotient is
an extension field. In that extension, multiplication of `a` by the canonical
root supplies the next no-root parameter. These are algebraic correctness
lemmas for the explicit binary tower constructor; they do not choose a root
by searching through the field.
-/

noncomputable section

namespace MIPRE.LowDegree.BinaryArtinSchreier

open Polynomial Module

variable {K : Type*} [Field K]

/-- The monic quadratic used by the characteristic-two tower. -/
def quadratic (a : K) : K[X] := X ^ 2 + X + C a

@[simp] theorem quadratic_natDegree (a : K) : (quadratic a).natDegree = 2 := by
  simpa [quadratic] using (natDegree_quadratic (a := (1 : K)) (b := 1) (c := a) one_ne_zero)

theorem quadratic_monic (a : K) : (quadratic a).Monic := by
  simpa [quadratic, Monic] using
    (leadingCoeff_quadratic (a := (1 : K)) (b := 1) (c := a) one_ne_zero)

@[simp] theorem quadratic_eval (a x : K) : (quadratic a).eval x = x ^ 2 + x + a := by
  simp [quadratic]

/-- Degree two reduces irreducibility to the explicit no-root property. -/
theorem quadratic_irreducible_iff (a : K) :
    Irreducible (quadratic a) ↔ ∀ x : K, x ^ 2 + x + a ≠ 0 := by
  constructor
  · intro h x
    simpa only [IsRoot, quadratic_eval] using
      (h.not_isRoot_of_natDegree_ne_one (by simp) (x := x))
  · intro h
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp)
    simpa only [IsRoot, quadratic_eval] using h

/-- The specified basis of every monic quadratic quotient, indexed by `Fin 2`. -/
def quadraticBasis (a : K) : Basis (Fin 2) K (AdjoinRoot (quadratic a)) :=
  (AdjoinRoot.powerBasis' (quadratic_monic a)).basis.reindex
    (finCongr (quadratic_natDegree a))

@[simp] theorem quadraticBasis_apply (a : K) (i : Fin 2) :
    quadraticBasis a i = AdjoinRoot.root (quadratic a) ^ (i : ℕ) := by
  rw [quadraticBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- Each element has its two coefficients in the specified quadratic power basis. -/
theorem exists_coordinates (a : K) (x : AdjoinRoot (quadratic a)) :
    ∃ u v : K, x = algebraMap K _ u + algebraMap K _ v * AdjoinRoot.root (quadratic a) := by
  refine ⟨(quadraticBasis a).repr x 0, (quadraticBasis a).repr x 1, ?_⟩
  have h := (quadraticBasis a).sum_repr x
  simpa only [Fin.sum_univ_two, quadraticBasis_apply, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, Algebra.smul_def, mul_one] using h.symm

/-- The coefficient of the root in a zero linear combination is zero. -/
theorem linear_coeff_eq_zero (a u v : K)
    (h : algebraMap K (AdjoinRoot (quadratic a)) u +
      algebraMap K _ v * AdjoinRoot.root (quadratic a) = 0) : v = 0 := by
  have h' : u • quadraticBasis a 0 + v • quadraticBasis a 1 = 0 := by
    simpa only [quadraticBasis_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      Algebra.smul_def, mul_one] using h
  have hc := congrArg (fun x => (quadraticBasis a).repr x 1) h'
  simpa only [map_add, map_smul, Basis.repr_self, map_zero, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Fin.zero_ne_one,
    if_false, if_true, mul_zero, zero_add, mul_one, Finsupp.zero_apply] using hc

/-- The root of the quadratic satisfies its defining Artin–Schreier equation. -/
theorem root_relation (a : K) :
    AdjoinRoot.root (quadratic a) ^ 2 + AdjoinRoot.root (quadratic a) +
      algebraMap K (AdjoinRoot (quadratic a)) a = 0 := by
  have h := AdjoinRoot.eval₂_root (quadratic a)
  change (X ^ 2 + X + C a : K[X]).eval₂ _ _ = 0 at h
  rw [eval₂_add, eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at h
  exact h

variable [CharP K 2]

/-- One no-root quadratic gives the next one over its explicitly presented extension. -/
theorem next_quadratic_irreducible (a : K) (ha : Irreducible (quadratic a)) :
    let : Fact (Irreducible (quadratic a)) := ⟨ha⟩
    Irreducible (quadratic
      (algebraMap K (AdjoinRoot (quadratic a)) a * AdjoinRoot.root (quadratic a))) := by
  let : Fact (Irreducible (quadratic a)) := ⟨ha⟩
  let : CharP (AdjoinRoot (quadratic a)) 2 := charP_of_injective_algebraMap'
    K (A := AdjoinRoot (quadratic a)) 2
  apply (quadratic_irreducible_iff _).2
  intro x hx
  obtain ⟨u, v, rfl⟩ := exists_coordinates a x
  have hr := root_relation a
  have hz :
      algebraMap K (AdjoinRoot (quadratic a)) (u ^ 2 + u + v ^ 2 * a) +
        algebraMap K _ (v ^ 2 + v + a) * AdjoinRoot.root (quadratic a) = 0 := by
    simp only [map_add, map_mul, map_pow]
    linear_combination (norm := skip) hx - (algebraMap K (AdjoinRoot (quadratic a)) v) ^ 2 * hr
    ring_nf
    simp [CharTwo.two_eq_zero]
  exact (quadratic_irreducible_iff a).1 ha v (linear_coeff_eq_zero a _ _ hz)

/-- The multiplicative next parameter is the uniform cubic expression in the new root. -/
theorem next_parameter_eq_cubic (a : K) (ha : Irreducible (quadratic a)) :
    let : Fact (Irreducible (quadratic a)) := ⟨ha⟩
    algebraMap K (AdjoinRoot (quadratic a)) a * AdjoinRoot.root (quadratic a) =
      AdjoinRoot.root (quadratic a) ^ 3 + AdjoinRoot.root (quadratic a) ^ 2 := by
  let : Fact (Irreducible (quadratic a)) := ⟨ha⟩
  let : CharP (AdjoinRoot (quadratic a)) 2 := charP_of_injective_algebraMap'
    K (A := AdjoinRoot (quadratic a)) 2
  rw [← CharTwo.add_eq_zero.mp (root_relation a)]
  ring

/-- The source's cubic expression therefore preserves the no-root invariant. -/
theorem cubic_quadratic_irreducible (a : K) (ha : Irreducible (quadratic a)) :
    let : Fact (Irreducible (quadratic a)) := ⟨ha⟩
    Irreducible (quadratic
      (AdjoinRoot.root (quadratic a) ^ 3 + AdjoinRoot.root (quadratic a) ^ 2)) := by
  let : Fact (Irreducible (quadratic a)) := ⟨ha⟩
  rw [← next_parameter_eq_cubic a ha]
  exact next_quadratic_irreducible a ha

/-- The initial binary quadratic has no root. -/
theorem binary_initial_irreducible : Irreducible (quadratic (1 : ZMod 2)) := by
  apply (quadratic_irreducible_iff _).2
  decide

omit [CharP K 2] in
/-- The quadratic root cannot already lie in the original field. -/
theorem root_not_mem_range (a : K) (ha : Irreducible (quadratic a)) :
    AdjoinRoot.root (quadratic a) ∉ (algebraMap K (AdjoinRoot (quadratic a))).range := by
  let : Fact (Irreducible (quadratic a)) := ⟨ha⟩
  rintro ⟨x, hx⟩
  have hr := root_relation a
  rw [← hx, ← map_pow, ← map_add, ← map_add] at hr
  have hz : x ^ 2 + x + a = 0 := (algebraMap K _).injective (hr.trans (map_zero _).symm)
  exact (quadratic_irreducible_iff a).1 ha x hz

/-- A binary annihilating polynomial of the old dimension gives the next
irreducible polynomial by substitution of `X² + X`. The hypothesis on `g`
is supplied by the explicit Frobenius orbit product, after coefficient descent. -/
theorem comp_quadratic_irreducible [Finite K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (t : ℕ)
    (hK : Module.finrank (ZMod 2) K = 2 ^ t)
    (a : K) (ha : Irreducible (quadratic a))
    (g : (ZMod 2)[X]) (hg : g.Monic) (hd : g.natDegree = 2 ^ t)
    (hz : aeval a g = 0) :
    Irreducible (g.comp (quadratic (0 : ZMod 2))) := by
  let : Fact (Irreducible (quadratic a)) := ⟨ha⟩
  let : CharP (AdjoinRoot (quadratic a)) 2 := charP_of_injective_algebraMap'
    K (A := AdjoinRoot (quadratic a)) 2
  let : Module.Finite K (AdjoinRoot (quadratic a)) := (quadratic_monic a).finite_adjoinRoot
  let : Module.Finite (ZMod 2) (AdjoinRoot (quadratic a)) :=
    Module.Finite.trans K (AdjoinRoot (quadratic a))
  let : Fintype K := Fintype.ofFinite K
  have hcard : Nat.card K = 2 ^ (2 ^ t) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hK]
  have hdim : Module.finrank K (AdjoinRoot (quadratic a)) = 2 := by
    rw [(AdjoinRoot.powerBasis' (quadratic_monic a)).finrank]
    exact quadratic_natDegree a
  have htotal : Module.finrank (ZMod 2) (AdjoinRoot (quadratic a)) = 2 ^ (t + 1) := by
    rw [← Module.finrank_mul_finrank (ZMod 2) K (AdjoinRoot (quadratic a)), hK, hdim,
      pow_succ]
  have hdeg := BinaryFiniteField.minpoly_natDegree_of_not_mem_range t hcard htotal
    (AdjoinRoot.root (quadratic a)) (root_not_mem_range a ha)
  have hi : IsIntegral (ZMod 2) (AdjoinRoot.root (quadratic a)) :=
    IsIntegral.of_finite (ZMod 2) _
  have hp : aeval (AdjoinRoot.root (quadratic a)) (g.comp (quadratic (0 : ZMod 2))) = 0 := by
    rw [aeval_comp]
    have hroot : aeval (AdjoinRoot.root (quadratic a)) (quadratic (0 : ZMod 2)) =
        algebraMap K (AdjoinRoot (quadratic a)) a := by
      change aeval (AdjoinRoot.root (quadratic a)) (X ^ 2 + X + C (0 : ZMod 2)) = _
      rw [map_add, map_add, map_pow, aeval_X, aeval_C, map_zero, add_zero]
      exact CharTwo.add_eq_zero.mp (root_relation a)
    rw [hroot]
    change aeval ((IsScalarTower.toAlgHom (ZMod 2) K (AdjoinRoot (quadratic a))) a) g = 0
    rw [aeval_algHom_apply, hz, map_zero]
  have heq : g.comp (quadratic (0 : ZMod 2)) =
      minpoly (ZMod 2) (AdjoinRoot.root (quadratic a)) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
      (hg.comp (quadratic_monic (0 : ZMod 2)) (by simp)) ((minpoly.dvd_iff).2 hp)
    rw [natDegree_comp, hd, quadratic_natDegree, hdeg, pow_succ]
  rw [heq]
  exact minpoly.irreducible hi

/-- Flattening the quadratic extension preserves the cubic no-root invariant.
Only the canonical embedding of the flat quotient is required; no search for
an isomorphism or a field element is part of this argument. -/
theorem comp_quadratic_cubic_irreducible [Finite K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (t : ℕ)
    (hK : Module.finrank (ZMod 2) K = 2 ^ t)
    (a : K) (ha : Irreducible (quadratic a))
    (g : (ZMod 2)[X]) (hg : g.Monic) (hd : g.natDegree = 2 ^ t)
    (hz : aeval a g = 0) :
    let : Fact (Irreducible (g.comp (quadratic (0 : ZMod 2)))) :=
      ⟨comp_quadratic_irreducible t hK a ha g hg hd hz⟩
    Irreducible (quadratic
      (AdjoinRoot.root (g.comp (quadratic (0 : ZMod 2))) ^ 3 +
        AdjoinRoot.root (g.comp (quadratic (0 : ZMod 2))) ^ 2)) := by
  let : Fact (Irreducible (g.comp (quadratic (0 : ZMod 2)))) :=
    ⟨comp_quadratic_irreducible t hK a ha g hg hd hz⟩
  let : Fact (Irreducible (quadratic a)) := ⟨ha⟩
  let : CharP (AdjoinRoot (quadratic a)) 2 := charP_of_injective_algebraMap'
    K (A := AdjoinRoot (quadratic a)) 2
  have hp : aeval (AdjoinRoot.root (quadratic a)) (g.comp (quadratic (0 : ZMod 2))) = 0 := by
    rw [aeval_comp]
    have hroot : aeval (AdjoinRoot.root (quadratic a)) (quadratic (0 : ZMod 2)) =
        algebraMap K (AdjoinRoot (quadratic a)) a := by
      change aeval (AdjoinRoot.root (quadratic a)) (X ^ 2 + X + C (0 : ZMod 2)) = _
      rw [map_add, map_add, map_pow, aeval_X, aeval_C, map_zero, add_zero]
      exact CharTwo.add_eq_zero.mp (root_relation a)
    rw [hroot]
    change aeval ((IsScalarTower.toAlgHom (ZMod 2) K (AdjoinRoot (quadratic a))) a) g = 0
    rw [aeval_algHom_apply, hz, map_zero]
  let φ := AdjoinRoot.liftAlgHom (g.comp (quadratic (0 : ZMod 2)))
    (Algebra.ofId (ZMod 2) (AdjoinRoot (quadratic a))) (AdjoinRoot.root (quadratic a)) hp
  have hφ : φ (AdjoinRoot.root (g.comp (quadratic (0 : ZMod 2)))) =
      AdjoinRoot.root (quadratic a) := AdjoinRoot.liftAlgHom_root _ _ _ _
  apply (quadratic_irreducible_iff _).2
  intro x hx
  have hx' := congrArg φ hx
  simp only [map_add, map_pow, map_zero, hφ] at hx'
  exact (quadratic_irreducible_iff _).1 (cubic_quadratic_irreducible a ha) (φ x) hx'

/-- Transport the canonical-root cubic invariant across equality of binary moduli. -/
theorem cubic_irreducible_congr {f g : (ZMod 2)[X]} (hfg : f = g)
    (hf : Irreducible f) (hg : Irreducible g)
    (hc : let : Fact (Irreducible g) := ⟨hg⟩
      Irreducible (quadratic (AdjoinRoot.root g ^ 3 + AdjoinRoot.root g ^ 2))) :
    let : Fact (Irreducible f) := ⟨hf⟩
    Irreducible (quadratic (AdjoinRoot.root f ^ 3 + AdjoinRoot.root f ^ 2)) := by
  subst g
  exact hc

end MIPRE.LowDegree.BinaryArtinSchreier

end

end

/- MIPRE.Foundations.LowDegree.BinaryCoprimeDegree -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Exact degrees of sums with coprime binary field degrees -/

noncomputable section

namespace MIPRE.LowDegree.BinaryFiniteField

open Polynomial

variable {R : Type*} [CommRing R] [CharP R 2]

theorem frobenius_comm (a b : ℕ) (x : R) :
    iterateFrobenius R 2 a (iterateFrobenius R 2 b x) =
      iterateFrobenius R 2 b (iterateFrobenius R 2 a x) := by
  rw [← iterateFrobenius_add_apply, Nat.add_comm a b, iterateFrobenius_add_apply]

omit [CharP R 2] in
theorem iterate_add_delta (F : R →+ R) (x d : R)
    (hx : F x = x + d) (hd : F d = d) (n : ℕ) : F^[n] x = x + n • d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_nsmul, hx, hd, succ_nsmul]
    abel

omit [CharP R 2] in
theorem nsmul_delta_eq_zero (F : R →+ R) (x : R) (n : ℕ)
    (hd : F (F x - x) = F x - x) (hx : F^[n] x = x) : n • (F x - x) = 0 := by
  have h := iterate_add_delta F x (F x - x) (by abel) hd n
  rw [hx] at h
  exact (add_left_cancel (show x + n • (F x - x) = x + 0 by simpa using h.symm))

/-- A period of a sum is a period of both summands when their given periods are coprime. -/
theorem frobenius_period_add_of_coprime (x y : R) (a b n : ℕ) (hab : a.Coprime b)
    (hx : iterateFrobenius R 2 a x = x) (hy : iterateFrobenius R 2 b y = y)
    (hs : iterateFrobenius R 2 n (x + y) = x + y) :
    iterateFrobenius R 2 n x = x ∧ iterateFrobenius R 2 n y = y := by
  let d := iterateFrobenius R 2 n x - x
  have hd : d = y - iterateFrobenius R 2 n y := by
    rw [map_add] at hs
    dsimp [d]
    linear_combination hs
  have hda : iterateFrobenius R 2 a d = d := by
    dsimp [d]
    rw [map_sub, frobenius_comm a n, hx]
  have hdb : iterateFrobenius R 2 b d = d := by
    rw [hd, map_sub, frobenius_comm b n, hy]
  have hpa : Function.IsPeriodicPt (frobenius R 2) a d := by
    change (frobenius R 2)^[a] d = d
    rw [iterate_frobenius]
    exact hda
  have hpb : Function.IsPeriodicPt (frobenius R 2) b d := by
    change (frobenius R 2)^[b] d = d
    rw [iterate_frobenius]
    exact hdb
  have hfix : Function.IsFixedPt (frobenius R 2) d := by
    have h := hpa.gcd hpb
    rw [hab.gcd_eq_one] at h
    simpa only [Function.IsPeriodicPt, Function.iterate_one] using h
  have hdn : iterateFrobenius R 2 n d = d := by
    rw [coe_iterateFrobenius]
    exact hfix.iterate n
  have hnx : (iterateFrobenius R 2 n)^[a] x = x := by
    rw [← iterateFrobenius_mul_apply, Nat.mul_comm n a, iterateFrobenius_mul_apply]
    exact Function.IsFixedPt.iterate hx n
  have hny : (iterateFrobenius R 2 n)^[b] y = y := by
    rw [← iterateFrobenius_mul_apply, Nat.mul_comm n b, iterateFrobenius_mul_apply]
    exact Function.IsFixedPt.iterate hy n
  have hax : a • d = 0 := nsmul_delta_eq_zero (iterateFrobenius R 2 n).toAddMonoidHom x a hdn hnx
  have hby : b • d = 0 := by
    have he : iterateFrobenius R 2 n y - y = -d := by rw [hd]; abel
    have hz := nsmul_delta_eq_zero (iterateFrobenius R 2 n).toAddMonoidHom y b
      (by
        change iterateFrobenius R 2 n (iterateFrobenius R 2 n y - y) =
          iterateFrobenius R 2 n y - y
        rw [he, map_neg, hdn]) hny
    change b • (iterateFrobenius R 2 n y - y) = 0 at hz
    simpa only [he, smul_neg, neg_eq_zero] using hz
  have hz : d = 0 := by
    apply AddMonoid.addOrderOf_eq_one_iff.mp
    apply Nat.dvd_one.mp
    rw [← hab.gcd_eq_one]
    exact Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hax)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hby)
  refine ⟨sub_eq_zero.mp hz, ?_⟩
  rw [hd] at hz
  exact (sub_eq_zero.mp hz).symm

variable {L : Type*} [Field L] [Algebra (ZMod 2) L]

/-- Binary minimal degree divides exactly the Frobenius periods of an integral element. -/
theorem minpoly_natDegree_dvd_iff_frobenius (x : L) (hx : IsIntegral (ZMod 2) x) (n : ℕ) :
    (minpoly (ZMod 2) x).natDegree ∣ n ↔ x ^ (2 ^ n) = x := by
  rw [(minpoly.irreducible hx).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, minpoly.dvd_iff]
  simp only [map_sub, map_pow, aeval_X, Nat.card_eq_fintype_card, ZMod.card, sub_eq_zero]

/-- Summing algebraic binary elements of coprime degrees multiplies their exact degrees. -/
theorem minpoly_natDegree_add_of_coprime (x y : L)
    (hx : IsIntegral (ZMod 2) x) (hy : IsIntegral (ZMod 2) y)
    (hab : (minpoly (ZMod 2) x).natDegree.Coprime (minpoly (ZMod 2) y).natDegree) :
    (minpoly (ZMod 2) (x + y)).natDegree =
      (minpoly (ZMod 2) x).natDegree * (minpoly (ZMod 2) y).natDegree := by
  let : CharP L 2 := charP_of_injective_ringHom (algebraMap (ZMod 2) L).injective 2
  let a := (minpoly (ZMod 2) x).natDegree
  let b := (minpoly (ZMod 2) y).natDegree
  let n := (minpoly (ZMod 2) (x + y)).natDegree
  have hsum := hx.add hy
  have hax : iterateFrobenius L 2 a x = x :=
    (minpoly_natDegree_dvd_iff_frobenius x hx a).mp dvd_rfl
  have hby : iterateFrobenius L 2 b y = y :=
    (minpoly_natDegree_dvd_iff_frobenius y hy b).mp dvd_rfl
  have hns : iterateFrobenius L 2 n (x + y) = x + y :=
    (minpoly_natDegree_dvd_iff_frobenius (x + y) hsum n).mp dvd_rfl
  obtain ⟨hnx, hny⟩ := frobenius_period_add_of_coprime x y a b n hab hax hby hns
  have han : a ∣ n := (minpoly_natDegree_dvd_iff_frobenius x hx n).mpr hnx
  have hbn : b ∣ n := (minpoly_natDegree_dvd_iff_frobenius y hy n).mpr hny
  have h₁ : a * b ∣ n := hab.mul_dvd_of_dvd_of_dvd han hbn
  have h₂ : n ∣ a * b := by
    apply (minpoly_natDegree_dvd_iff_frobenius (x + y) hsum (a * b)).mpr
    change iterateFrobenius L 2 (a * b) (x + y) = x + y
    rw [map_add]
    have hpx : iterateFrobenius L 2 (a * b) x = x := by
      rw [iterateFrobenius_mul_apply]
      exact Function.IsFixedPt.iterate hax b
    have hpy : iterateFrobenius L 2 (a * b) y = y := by
      rw [Nat.mul_comm a b, iterateFrobenius_mul_apply]
      exact Function.IsFixedPt.iterate hby a
    rw [hpx, hpy]
  exact Nat.dvd_antisymm h₂ h₁

end MIPRE.LowDegree.BinaryFiniteField

end

end

/- MIPRE.Foundations.LowDegree.FiniteVariables -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-!
# Restricting polynomials to an embedded set of variables

Setting all other variables to zero preserves every individual-degree bound.
This lets circuit polynomials be written with natural-number input and gate
indices, then restricted to the exact finite variable count used by the PCP.
-/

noncomputable section

namespace MIPRE.LowDegree

open MvPolynomial
open scoped Classical

variable {σ τ F : Type*} [CommRing F] {f : σ → τ} (hf : Function.Injective f)

/-- Extend values by zero outside an embedded set of coordinates. -/
def extendZero (x : σ → F) (j : τ) : F :=
  if h : j ∈ Set.range f then x ((Equiv.ofInjective f hf).symm ⟨j, h⟩) else 0

@[simp] theorem extendZero_apply (x : σ → F) (i : σ) : extendZero hf x (f i) = x i := by
  simp [extendZero, Equiv.ofInjective_symm_apply]

/-- Evaluation after restriction equals evaluation at the zero extension. -/
theorem eval_killCompl (p : MvPolynomial τ F) (x : σ → F) :
    eval x (killCompl hf p) = eval (extendZero hf x) p := by
  have he : (eval x).comp (killCompl hf).toRingHom = eval (extendZero hf x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        killCompl, aeval_X, eval_X, extendZero]
      split <;> simp
  exact RingHom.congr_fun he p

/-- A useful form of restriction correctness: any zero extension agrees. -/
theorem eval_killCompl_eq (p : MvPolynomial τ F) (x : σ → F) (y : τ → F)
    (hxy : ∀ i, y (f i) = x i) (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    eval x (killCompl hf p) = eval y p := by
  rw [eval_killCompl]
  have he : extendZero hf x = y := by
    funext j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      rw [extendZero_apply, hxy]
    · simp [extendZero, hj, hy j hj]
  rw [he]

/-- Restriction cannot increase the degree of any retained coordinate. -/
theorem degreeOf_killCompl_le (p : MvPolynomial τ F) (i : σ) :
    (killCompl hf p).degreeOf i ≤ p.degreeOf (f i) := by
  rw [← degreeOf_rename_of_injective hf i]
  simp only [degreeOf_eq_sup]
  exact Finset.sup_mono (support_rename_killCompl_subset hf)

end MIPRE.LowDegree

end

end

/- MIPRE.Foundations.LowDegree.ZeroBasis -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-!
# Certificates for polynomials vanishing on the Boolean cube

The paper's `prop:zero-basis`, used in classical PCP completeness. Reduction by
`X i * (1 - X i)` preserves every individual-degree bound. This is stronger than
the total-degree bound in the general combinatorial Nullstellensatz.
-/

noncomputable section

namespace MIPRE.LowDegree

open Finset MvPolynomial

variable {F : Type*} [Field F] {m : ℕ}

/-- The univariate Boolean-cube constraint at coordinate `i`. -/
def cubeZero (i : Fin m) : MvPolynomial (Fin m) F := X i * (1 - X i)

@[simp] theorem eval_cubeZero (i : Fin m) (y : Fin m → Bool) :
    eval (pt y) (cubeZero i : MvPolynomial (Fin m) F) = 0 := by
  cases h : y i <;> simp [cubeZero, pt, ofBool, h]

theorem degreeOf_divMonomial_le (f : MvPolynomial (Fin m) F)
    (s : Fin m →₀ ℕ) (j : Fin m) :
    (f.divMonomial s).degreeOf j ≤ f.degreeOf j - s j := by
  apply degreeOf_le_iff.mpr
  intro e he
  have he' : s + e ∈ f.support := by
    simpa only [mem_support_iff, coeff_divMonomial] using he
  have h := degreeOf_le_iff.mp (le_refl (f.degreeOf j)) _ he'
  simp only [Finsupp.add_apply] at h
  omega

theorem degreeOf_modMonomial_le (f : MvPolynomial (Fin m) F)
    (s : Fin m →₀ ℕ) (j : Fin m) :
    (f.modMonomial s).degreeOf j ≤ f.degreeOf j := by
  apply degreeOf_le_iff.mpr
  intro e he
  have hn : ¬ s ≤ e := by
    intro h
    have := coeff_modMonomial_of_le f h
    exact (mem_support_iff.mp he) this
  have he' : e ∈ f.support := by
    simpa only [mem_support_iff, coeff_modMonomial_of_not_le f hn] using he
  exact degreeOf_le_iff.mp (le_refl (f.degreeOf j)) e he'

theorem degreeOf_mod_square_le_one (f : MvPolynomial (Fin m) F) (i : Fin m) :
    (f.modMonomial (Finsupp.single i 2)).degreeOf i ≤ 1 := by
  apply degreeOf_le_iff.mpr
  intro e he
  by_contra! hn
  have hs : Finsupp.single i 2 ≤ e := Finsupp.single_le_iff.mpr (by omega)
  exact (mem_support_iff.mp he) (coeff_modMonomial_of_le f hs)

/-- Eliminate powers of one variable, without increasing any individual degree. -/
theorem exists_cubeZero_division (f : MvPolynomial (Fin m) F) (i : Fin m) :
    ∃ c r : MvPolynomial (Fin m) F,
      f = c * cubeZero i + r ∧
      (∀ j, c.degreeOf j ≤ f.degreeOf j) ∧
      (∀ j, r.degreeOf j ≤ f.degreeOf j) ∧ r.degreeOf i ≤ 1 := by
  generalize hn : f.degreeOf i = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hsmall : f.degreeOf i ≤ 1
    · exact ⟨0, f, by simp, by simp, fun _ => le_rfl, hsmall⟩
    let s : Fin m →₀ ℕ := Finsupp.single i 2
    let q := f.divMonomial s
    let t := f.modMonomial s
    let r₀ := t + q * X i
    have hq (j : Fin m) : q.degreeOf j ≤ f.degreeOf j - s j :=
      degreeOf_divMonomial_le f s j
    have hq' (j : Fin m) : q.degreeOf j ≤ f.degreeOf j := (hq j).trans (Nat.sub_le ..)
    have ht (j : Fin m) : t.degreeOf j ≤ f.degreeOf j := degreeOf_modMonomial_le f s j
    have hti : t.degreeOf i ≤ 1 := degreeOf_mod_square_le_one f i
    have hqi : q.degreeOf i ≤ f.degreeOf i - 2 := by simpa [s] using hq i
    have hr₀i : r₀.degreeOf i < f.degreeOf i := by
      have h := (degreeOf_add_le i t (q * X i)).trans
        (max_le_max hti (degreeOf_mul_X_self i q))
      change r₀.degreeOf i ≤ _ at h
      omega
    have hr₀ (j : Fin m) : r₀.degreeOf j ≤ f.degreeOf j := by
      by_cases hji : j = i
      · subst j; exact hr₀i.le
      · exact (degreeOf_add_le j t (q * X i)).trans
          (max_le (ht j) (by rw [degreeOf_mul_X_of_ne q hji]; exact hq' j))
    have hf : f = -q * cubeZero i + r₀ := by
      have he := divMonomial_add_modMonomial f s
      have hs : (monomial s (1 : F)) = (X i : MvPolynomial (Fin m) F) ^ 2 := by
        simp [s, X_pow_eq_monomial]
      rw [hs] at he
      change X i ^ 2 * q + t = f at he
      rw [← he]
      dsimp [cubeZero, r₀]
      ring
    obtain ⟨c, r, hcr, hc, hr, hri⟩ := ih (r₀.degreeOf i) (by omega) r₀ rfl
    refine ⟨-q + c, r, ?_, ?_, fun j => (hr j).trans (hr₀ j), hri⟩
    · rw [hf, hcr]; ring
    · intro j
      exact (degreeOf_add_le j (-q) c).trans
        (max_le (by simpa using hq' j) ((hc j).trans (hr₀ j)))

/-- Simultaneous reduction in a finite set of coordinates. -/
theorem exists_cube_remainder (f : MvPolynomial (Fin m) F) (S : Finset (Fin m)) :
    ∃ (c : Fin m → MvPolynomial (Fin m) F) (r : MvPolynomial (Fin m) F),
      f = (∑ i, c i * cubeZero i) + r ∧
      (∀ i j, (c i).degreeOf j ≤ f.degreeOf j) ∧
      (∀ j, r.degreeOf j ≤ f.degreeOf j) ∧ (∀ i ∈ S, r.degreeOf i ≤ 1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, f, by simp, by simp, fun _ => le_rfl, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨c, r, hf, hc, hr, hS⟩ := ih
    obtain ⟨a, r', ha, had, hrd, hri⟩ := exists_cubeZero_division r i
    let c' := fun j => c j + if j = i then a else 0
    have hsum : (∑ j, c' j * cubeZero j) = (∑ j, c j * cubeZero j) + a * cubeZero i := by
      simp [c', add_mul, Finset.sum_add_distrib, ite_mul]
    refine ⟨c', r', ?_, ?_, fun j => (hrd j).trans (hr j), ?_⟩
    · rw [hsum, hf, ha]; ring
    · intro j l
      apply (degreeOf_add_le l (c j) _).trans
      apply max_le (hc j l)
      split_ifs
      · exact (had l).trans (hr l)
      · simp
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hri
      · exact (hrd j).trans (hS j hj)

/-- **Boolean-cube zero basis**, with individual-degree bounds on every certificate.
The equality is an identity of polynomials, not only an equality of functions. -/
theorem exists_zero_basis (f : MvPolynomial (Fin m) F) {d : ℕ}
    (hd : ∀ i, f.degreeOf i ≤ d) (hf : ∀ y : Fin m → Bool, eval (pt y) f = 0) :
    ∃ c : Fin m → MvPolynomial (Fin m) F,
      f = ∑ i, c i * cubeZero i ∧ ∀ i j, (c i).degreeOf j ≤ d := by
  classical
  obtain ⟨c, r, hfr, hc, _, hr⟩ := exists_cube_remainder f univ
  have heval (y : Fin m → Bool) : eval (pt y) r = 0 := by
    have h := hf y
    rw [hfr, map_add, map_sum] at h
    simpa using h
  have hz : r = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset r (fun _ => {0, 1})
    · intro i
      have := hr i (mem_univ i)
      simpa using Nat.lt_succ_of_le this
    · intro x hx
      let y : Fin m → Bool := fun i => decide (x i = 1)
      have hxy : pt y = x := by
        funext i
        have h := hx i
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> simp [pt, y, ofBool, h]
      simpa [hxy] using heval y
  exact ⟨c, by simpa [hz] using hfr, fun i j => (hc i j).trans (hd j)⟩

end MIPRE.LowDegree

end

end

/- MIPRE.Foundations.LowDegree.NormalBasis -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# A self-dual normal basis exists in characteristic two and odd degree

This is the existence half of blueprint `lem:self-dual-basis`: over a finite field of
characteristic two, an extension of odd degree admits a basis that is simultaneously normal
(a Frobenius orbit) and self-dual for the trace form.

The argument is the short one. Fix the normal element `α` Mathlib's normal basis theorem
supplies and let `c ∈ F[G]`, `G = Gal(K/F)`, be its Gram element, with `c_g = tr(α · gα)`.
Writing `ofAlg a` for the element with normal-basis coordinates `a`, the Gram element
transforms as
`gramPair (ofAlg a) (ofAlg a) = a · τa · c`,
where `τ` is the involution induced by `g ↦ g⁻¹` (`gramPair_ofAlg`). Nondegeneracy of the
trace form makes `c` a unit (`isUnit_gram`), and `c` is `τ`-fixed, hence so is `c⁻¹`. Since
`|G| = [K : F]` is odd and the characteristic is two, squaring is bijective on `F[G]`
(`mul_self_bijective'`), so `exists_mul_involute_eq` of
`MIPRE.Foundations.LowDegree.SelfDualize` produces `a` with `a · τa = c⁻¹`. Then
`β = ofAlg a` has Gram element `1`, i.e. its Frobenius orbit is orthonormal.

What is *not* here is the `poly(k)` algorithm that produces such a basis; the blueprint's
`lem:self-dual-basis` still waits on that half.
-/

namespace MIPRE.LowDegree

open Finset

/-! ## Squaring on a group algebra, multiplicatively -/

section MulSelfDualize

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
variable {F : Type*} [Field F] [Fintype F]

omit [DecidableEq G] in
/-- In a finite abelian group of odd order, squaring is injective. -/
theorem mul_self_injective (hG : Odd (Fintype.card G)) :
    Function.Injective fun g : G => g * g := by
  intro a b hab
  simp only at hab
  have h2 : (a / b) * (a / b) = 1 := by
    have e : (a / b) * (a / b) = (a * a) / (b * b) := div_mul_div_comm a b a b
    rw [e, hab, div_self']
  have hord : orderOf (a / b) ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h2)
  have hcard : orderOf (a / b) ∣ Fintype.card G := orderOf_dvd_card
  have hcop : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.mpr hG
  have hdvd : orderOf (a / b) ∣ 1 := hcop ▸ Nat.dvd_gcd hord hcard
  exact div_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))

omit [Fintype G] [DecidableEq G] [Fintype F] in
theorem two_eq_zero' (hF : CharP F 2) : (2 : MonoidAlgebra F G) = 0 := by
  have h : ((2 : ℕ) : F) = 0 := by
    have := hF
    exact CharP.cast_eq_zero F 2
  rw [show (2 : MonoidAlgebra F G) = MonoidAlgebra.single 1 (2 : F) from rfl,
    show (2 : F) = ((2 : ℕ) : F) from by norm_num, h, MonoidAlgebra.single_zero]

omit [Fintype F] in
/-- The coefficient of a square, at a squared index. -/
theorem coeff_mul_self' (hF : CharP F 2) (hG : Odd (Fintype.card G))
    (z : MonoidAlgebra F G) (g : G) :
    (z * z).coeff (g * g) = z.coeff g * z.coeff g := by
  have h2 : (2 : F) = 0 := by
    have := hF
    have h := CharP.cast_eq_zero F 2
    rwa [show ((2 : ℕ) : F) = (2 : F) from by norm_num] at h
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [add_mul_self_char_two (two_eq_zero' (G := G) hF), MonoidAlgebra.coeff_add,
        Finsupp.add_apply, hx, hy, MonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [add_mul_self_char_two h2]
  | single m r =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
        MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : m = g
      · simp [h]
      · rw [if_neg h, if_neg (fun he => h (mul_self_injective hG he)), mul_zero]

/-- **Squaring is bijective on `F[G]`**, multiplicatively. -/
theorem mul_self_bijective' (hF : CharP F 2) (hG : Odd (Fintype.card G)) :
    Function.Bijective fun x : MonoidAlgebra F G => x * x := by
  have : Finite (MonoidAlgebra F G) :=
    Finite.of_injective MonoidAlgebra.coeff MonoidAlgebra.coeff_injective
  refine Finite.injective_iff_bijective.mp fun x y hxy => ?_
  have hz : (x - y) * (x - y) = 0 := by
    have e : (x - y) * (x - y) = x * x - y * y - 2 * (x * y) + 2 * (y * y) := by ring
    rw [e, hxy, sub_self, two_eq_zero' (G := G) hF, zero_mul, zero_mul, zero_sub, neg_zero,
      add_zero]
  refine sub_eq_zero.mp (MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_))
  have h := coeff_mul_self' hF hG (x - y) g
  rw [hz] at h
  simpa using (mul_self_eq_zero.mp h.symm)

end MulSelfDualize

/-! ## The Gram element of a Frobenius orbit -/

section Existence

attribute [local instance] IsCyclic.commGroup

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] [Finite K]
  [FiniteDimensional F K] [IsGalois F K]

/-- The normal element Mathlib's normal basis theorem supplies. -/
noncomputable def normalElt : K := IsGalois.normalBasis F K 1

/-- The involution of the group algebra induced by `g ↦ g⁻¹`. -/
noncomputable def galStar :
    MonoidAlgebra F (K ≃ₐ[F] K) ≃+* MonoidAlgebra F (K ≃ₐ[F] K) :=
  (MonoidAlgebra.domCongr F F (MulEquiv.inv (K ≃ₐ[F] K))).toRingEquiv

/-- The Gram element of a pair: its coefficient at `g` is `tr(x · g y)`. For `x = y` the
Gram matrix of the Frobenius orbit of `x` is the circulant this determines. -/
noncomputable def gramPair (x y : K) : MonoidAlgebra F (K ≃ₐ[F] K) :=
  .ofCoeff (Finsupp.equivFunOnFinite.symm fun g => Algebra.trace F K (x * g y))

/-- The element of `K` with normal-basis coordinates `a`. -/
noncomputable def ofAlg (a : MonoidAlgebra F (K ≃ₐ[F] K)) : K :=
  (IsGalois.normalBasis F K).repr.symm a.coeff

variable {F K}

omit [Fintype F] [Finite K] [IsGalois F K] in
@[simp] theorem coeff_gramPair (x y : K) (g : K ≃ₐ[F] K) :
    (gramPair F K x y).coeff g = Algebra.trace F K (x * g y) := rfl

omit [Fintype F] [FiniteDimensional F K] [IsGalois F K] in
@[simp] theorem coeff_galStar (a : MonoidAlgebra F (K ≃ₐ[F] K)) (g : K ≃ₐ[F] K) :
    (galStar F K a).coeff g = a.coeff g⁻¹ := by
  simp [galStar]

omit [Fintype F] in
theorem normalBasis_eq (g : K ≃ₐ[F] K) :
    IsGalois.normalBasis F K g = g (normalElt F K) :=
  IsGalois.normalBasis_apply g

omit [Fintype F] [Finite K] in
/-- The trace is invariant under the Galois action. -/
theorem trace_algEquiv (σ : K ≃ₐ[F] K) (x : K) :
    Algebra.trace F K (σ x) = Algebra.trace F K x := by
  apply FaithfulSMul.algebraMap_injective F K
  rw [_root_.trace_eq_sum_automorphisms (K := F) (σ x),
    _root_.trace_eq_sum_automorphisms (K := F) x]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun ρ => rfl

omit [Fintype F] in
/-- The trace pairing of two members of one Frobenius orbit depends only on their ratio. -/
theorem trace_orbit (σ τ : K ≃ₐ[F] K) (x : K) :
    Algebra.trace F K (σ x * τ x) = Algebra.trace F K (x * (σ⁻¹ * τ) x) := by
  have h : σ (x * (σ⁻¹ * τ) x) = σ x * τ x := by
    rw [map_mul, ← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [← h, trace_algEquiv]

omit [Fintype F] in
theorem ofAlg_eq (a : MonoidAlgebra F (K ≃ₐ[F] K)) :
    ofAlg F K a = ∑ g, a.coeff g • g (normalElt F K) := by
  rw [ofAlg, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype]
  · exact Finset.sum_congr rfl fun g _ => by rw [normalBasis_eq]
  · intro i
    exact zero_smul _ _

omit [Fintype F] in
/-- **The Gram element transforms by `a ↦ a · τa · c`.** This is the identity the whole
self-dualization rests on: the Gram matrix of the orbit of `ofAlg a` is the circulant of
`a · τ a · c`, where `c` is the Gram element of the normal element itself. -/
theorem gramPair_ofAlg (a b : MonoidAlgebra F (K ≃ₐ[F] K)) :
    gramPair F K (ofAlg F K a) (ofAlg F K b)
      = a * galStar F K b * gramPair F K (normalElt F K) (normalElt F K) := by
  set c := gramPair F K (normalElt F K) (normalElt F K) with hc
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  have hL : (gramPair F K (ofAlg F K a) (ofAlg F K b)).coeff g
      = ∑ σ, ∑ ρ, a.coeff σ * b.coeff ρ * c.coeff (σ⁻¹ * (g * ρ)) := by
    rw [coeff_gramPair, ofAlg_eq, ofAlg_eq, map_sum, Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [map_smul, smul_mul_smul_comm, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [hc, coeff_gramPair, ← AlgEquiv.mul_apply, trace_orbit, mul_assoc σ⁻¹ g ρ]
  have hR : (a * galStar F K b * c).coeff g
      = ∑ σ, ∑ ρ, a.coeff σ * b.coeff ρ * c.coeff (σ⁻¹ * (g * ρ)) := by
    have hab : ∀ u : K ≃ₐ[F] K, (a * galStar F K b).coeff u
        = ∑ σ, a.coeff σ * b.coeff (u⁻¹ * σ) := by
      intro u
      rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [coeff_galStar]
      congr 2
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
    rw [Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) => by rw [hab u, Finset.sum_mul],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine (Fintype.sum_equiv ((Equiv.inv (K ≃ₐ[F] K)).trans (Equiv.mulLeft σ)) _ _
      fun ρ => ?_).symm
    show a.coeff σ * b.coeff ρ * c.coeff (σ⁻¹ * (g * ρ))
      = a.coeff σ * b.coeff ((σ * ρ⁻¹)⁻¹ * σ) * c.coeff ((σ * ρ⁻¹)⁻¹ * g)
    have e1 : (σ * ρ⁻¹)⁻¹ * σ = ρ := by
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    have e2 : (σ * ρ⁻¹)⁻¹ * g = σ⁻¹ * (g * ρ) := by
      rw [mul_inv_rev, inv_inv]
      simp [mul_comm, mul_assoc]
    rw [e1, e2]
  rw [hL, hR]

/-! ## The Gram element is a unit -/

omit [Fintype F] [FiniteDimensional F K] [IsGalois F K] in
theorem galStar_galStar (a : MonoidAlgebra F (K ≃ₐ[F] K)) :
    galStar F K (galStar F K a) = a := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  simp

omit [Fintype F] in
/-- The Gram element of an orbit is fixed by the involution: the Gram matrix is symmetric. -/
theorem galStar_gramPair_self (x : K) :
    galStar F K (gramPair F K x x) = gramPair F K x x := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  rw [coeff_galStar, coeff_gramPair, coeff_gramPair, ← trace_algEquiv g (x * g⁻¹ x), map_mul,
    ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, mul_comm]

omit [Fintype F] [Finite K] in
theorem ofAlg_bijective : Function.Bijective (ofAlg F K) := by
  constructor
  · intro a b h
    exact MonoidAlgebra.coeff_injective ((IsGalois.normalBasis F K).repr.symm.injective h)
  · intro x
    exact ⟨.ofCoeff ((IsGalois.normalBasis F K).repr x), by simp [ofAlg]⟩

/-- **The Gram element of a normal element is a unit**: the Gram matrix of a basis under the
nondegenerate trace form is invertible. -/
theorem isUnit_gram : IsUnit (gramPair F K (normalElt F K) (normalElt F K)) := by
  have hfs : Finite ((K ≃ₐ[F] K) →₀ F) :=
    Finite.of_injective (fun f => (f : (K ≃ₐ[F] K) → F)) DFunLike.coe_injective
  have hfin : Finite (MonoidAlgebra F (K ≃ₐ[F] K)) :=
    Finite.of_injective MonoidAlgebra.coeff MonoidAlgebra.coeff_injective
  have hinj : Function.Injective
      fun z => gramPair F K (normalElt F K) (normalElt F K) * z := by
    intro z w h
    simp only at h
    have hz : gramPair F K (normalElt F K) (normalElt F K) * (z - w) = 0 := by
      rw [mul_sub, h, sub_self]
    refine sub_eq_zero.mp ?_
    have hall : ∀ x : K,
        Algebra.trace F K (ofAlg F K (galStar F K (z - w)) * x) = 0 := by
      intro x
      obtain ⟨a, rfl⟩ := (ofAlg_bijective (F := F) (K := K)).surjective x
      have key := gramPair_ofAlg a (galStar F K (z - w))
      rw [galStar_galStar] at key
      have h1 := congrArg (fun u : MonoidAlgebra F (K ≃ₐ[F] K) => u.coeff 1) key
      simp only [coeff_gramPair, AlgEquiv.one_apply] at h1
      rw [mul_comm (ofAlg F K (galStar F K (z - w))), h1, mul_assoc,
        mul_comm (z - w) (gramPair F K (normalElt F K) (normalElt F K)), hz, mul_zero]
      simp
    have hy0 : ofAlg F K (galStar F K (z - w)) = 0 :=
      (_root_.traceForm_nondegenerate F K).1 _ fun x => by
        rw [Algebra.traceForm_apply]
        exact hall x
    have hz0 : galStar F K (z - w) = 0 :=
      (ofAlg_bijective (F := F) (K := K)).injective
        (by rw [hy0, show ofAlg F K 0 = 0 from by simp [ofAlg]])
    have h2 := congrArg (galStar F K) hz0
    rwa [galStar_galStar, map_zero] at h2
  obtain ⟨z, hz⟩ := (Finite.injective_iff_bijective.mp hinj).surjective 1
  exact ⟨⟨_, z, hz, by rw [mul_comm]; exact hz⟩, rfl⟩

/-! ## A self-dual normal element, and the basis -/

variable (F K)

/-- **A self-dual normal element.** In characteristic two and odd degree there is a `β` whose
Frobenius orbit is orthonormal for the trace form. This is `exists_mul_involute_eq` applied to
the inverse of the Gram element, which is fixed by the involution because the Gram element is
and inverses are unique. -/
theorem exists_gramPair_eq_one (hF : CharP F 2) (hodd : Odd (Module.finrank F K)) :
    ∃ β : K, gramPair F K β β = 1 := by
  classical
  have hcard : Odd (Fintype.card (K ≃ₐ[F] K)) := by
    convert hodd using 2
    exact Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank F K)
  obtain ⟨cu, hcu⟩ := isUnit_gram (F := F) (K := K)
  have hgc : galStar F K (gramPair F K (normalElt F K) (normalElt F K))
      = gramPair F K (normalElt F K) (normalElt F K) := galStar_gramPair_self _
  have hinv : (↑cu⁻¹ : MonoidAlgebra F (K ≃ₐ[F] K)) *
      gramPair F K (normalElt F K) (normalElt F K) = 1 := by
    rw [← hcu]
    exact cu.inv_mul
  have h1 : galStar F K (↑cu⁻¹ : MonoidAlgebra F (K ≃ₐ[F] K)) *
      gramPair F K (normalElt F K) (normalElt F K) = 1 := by
    conv_lhs => rw [← hgc]
    rw [← map_mul, hinv, map_one]
  have hstar : galStar F K (↑cu⁻¹ : MonoidAlgebra F (K ≃ₐ[F] K)) = ↑cu⁻¹ := by
    calc galStar F K (↑cu⁻¹ : MonoidAlgebra F (K ≃ₐ[F] K))
        = galStar F K (↑cu⁻¹) *
            (gramPair F K (normalElt F K) (normalElt F K) * ↑cu⁻¹) := by
          rw [mul_comm (gramPair F K (normalElt F K) (normalElt F K)), hinv, mul_one]
      _ = galStar F K (↑cu⁻¹) * gramPair F K (normalElt F K) (normalElt F K) * ↑cu⁻¹ := by
          ring
      _ = ↑cu⁻¹ := by rw [h1, one_mul]
  obtain ⟨a, ha⟩ := exists_mul_involute_eq (galStar F K)
    (fun x y h => (mul_self_bijective' hF hcard).injective h)
    (fun y => (mul_self_bijective' hF hcard).surjective y) hstar
  exact ⟨ofAlg F K a, by rw [gramPair_ofAlg, ha, hinv]⟩

variable {F K}

theorem trace_frobOrbit_eq (β : K) (i j : ℕ) :
    Algebra.trace F K (β ^ (Fintype.card F ^ i) * β ^ (Fintype.card F ^ j))
      = (gramPair F K β β).coeff
          (((FiniteField.frobeniusAlgEquivOfAlgebraic F K) ^ i)⁻¹ *
            (FiniteField.frobeniusAlgEquivOfAlgebraic F K) ^ j) := by
  have hpow : ∀ n : ℕ, (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ n) β
      = β ^ (Fintype.card F ^ n) := fun n => by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rw [← hpow i, ← hpow j, trace_orbit, ← coeff_gramPair]

/-- The Frobenius orbit of a self-dual normal element is orthonormal: the diagonal. -/
theorem trace_frobOrbit_self {β : K} (hβ : gramPair F K β β = 1) {i j : ℕ}
    (h : (FiniteField.frobeniusAlgEquivOfAlgebraic F K) ^ i
      = (FiniteField.frobeniusAlgEquivOfAlgebraic F K) ^ j) :
    Algebra.trace F K (β ^ (Fintype.card F ^ i) * β ^ (Fintype.card F ^ j)) = 1 := by
  rw [trace_frobOrbit_eq, hβ,
    show (1 : MonoidAlgebra F (K ≃ₐ[F] K)) = MonoidAlgebra.single 1 1 from rfl,
    MonoidAlgebra.coeff_single, h, inv_mul_cancel, Finsupp.single_eq_same]

/-- The Frobenius orbit of a self-dual normal element is orthonormal: off the diagonal. -/
theorem trace_frobOrbit_ne {β : K} (hβ : gramPair F K β β = 1) {i j : ℕ}
    (h : (FiniteField.frobeniusAlgEquivOfAlgebraic F K) ^ i
      ≠ (FiniteField.frobeniusAlgEquivOfAlgebraic F K) ^ j) :
    Algebra.trace F K (β ^ (Fintype.card F ^ i) * β ^ (Fintype.card F ^ j)) = 0 := by
  have hne : (1 : K ≃ₐ[F] K) ≠ ((FiniteField.frobeniusAlgEquivOfAlgebraic F K) ^ i)⁻¹ *
      (FiniteField.frobeniusAlgEquivOfAlgebraic F K) ^ j := by
    intro he
    refine h ?_
    have h2 := congrArg (fun u => (FiniteField.frobeniusAlgEquivOfAlgebraic F K) ^ i * u) he
    simpa [mul_inv_cancel_left] using h2
  rw [trace_frobOrbit_eq, hβ,
    show (1 : MonoidAlgebra F (K ≃ₐ[F] K)) = MonoidAlgebra.single 1 1 from rfl,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' hne]

variable (F K)

/-- **A self-dual normal basis exists** when the characteristic is two and the degree is odd
(the existence half of blueprint `lem:self-dual-basis`). -/
theorem exists_isSelfDualBasis_isNormalBasis (hF : CharP F 2)
    (hodd : Odd (Module.finrank F K)) :
    ∃ b : Module.Basis (Fin (Module.finrank F K)) F K, IsSelfDualBasis b ∧ IsNormalBasis b := by
  classical
  obtain ⟨β, hβ⟩ := exists_gramPair_eq_one F K hF hodd
  have horth : ∀ i j : Fin (Module.finrank F K),
      Algebra.trace F K (β ^ (Fintype.card F ^ (i : ℕ)) * β ^ (Fintype.card F ^ (j : ℕ)))
        = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · rw [if_pos h]
      exact trace_frobOrbit_self hβ (by rw [h])
    · rw [if_neg h]
      exact trace_frobOrbit_ne hβ fun he =>
        h ((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K).injective he)
  have hli : LinearIndependent F
      (fun i : Fin (Module.finrank F K) => β ^ (Fintype.card F ^ (i : ℕ))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h2 := congrArg (fun x => Algebra.trace F K (x * β ^ (Fintype.card F ^ (j : ℕ)))) hg
    simp only [zero_mul, map_zero, Finset.sum_mul, map_sum] at h2
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => by
      rw [smul_mul_assoc, map_smul, horth i j, smul_eq_mul]] at h2
    simpa using h2
  have : Nonempty (Fin (Module.finrank F K)) := ⟨⟨0, Module.finrank_pos⟩⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), ?_, ?_⟩
  · intro i j
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact horth i j
  · exact ⟨β, fun i => by rw [coe_basisOfLinearIndependentOfCardEqFinrank]⟩

/-- **A self-dual normal basis of `𝔽_{2^k}` over `𝔽₂` exists for every odd `k`** --- the
existence half of blueprint `lem:self-dual-basis`, on Mathlib's normal basis theorem and the
self-dualization of `lem:group-algebra-selfdualization`. -/
theorem exists_selfDualNormalBasis_two (k : ℕ) (hk : Odd k) :
    ∃ b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k),
      IsSelfDualBasis b ∧ IsNormalBasis b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 k) = k := GaloisField.finrank 2 hk0
  obtain ⟨b, hsd, hnb⟩ := exists_isSelfDualBasis_isNormalBasis (ZMod 2) (GaloisField 2 k)
    (ZMod.charP 2) (by rw [hfr]; exact hk)
  refine ⟨b.reindex (finCongr hfr), fun i j => ?_, ?_⟩
  · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, hsd]
    by_cases h : i = j
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg fun he => h ((finCongr hfr).symm.injective he)]
  · obtain ⟨α, hα⟩ := hnb
    refine ⟨α, fun i => ?_⟩
    rw [Module.Basis.reindex_apply, hα]
    simp

end Existence

end MIPRE.LowDegree

end


