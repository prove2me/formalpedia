-- Prove2me | solution 1 for FourCubes.Minimum.pole_progression_of_fresh_residues
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:01:20.521596+00:00
-- url     : https://prove2.me/submissions/e6708e53-56c9-4b77-b2f7-76c1a2146586

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Theorems.hex_53.hex_24.Thm_FourCubes_Minimum_progression_avoids_of_fresh_residues

set_option autoImplicit false


section

/-! The integral-preimage obstruction in Section 4, once the residue
witnesses at the poles have been constructed. -/
namespace FourCubes.Minimum

/-- A reduced denominator that vanishes modulo the witness prime
cannot divide a numerator that is nonzero there. -/
private theorem no_integral_coordinate_at_pole {q numerator denominator : ℤ}
    (hd : q ∣ denominator) (hn : ¬ q ∣ numerator) :
    ¬ ∃ t : ℤ, numerator = denominator * t := by
  rintro ⟨t, rfl⟩
  exact hn (dvd_mul_of_dvd_left hd t)













end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial

private theorem eval_modEq_of_point_modEq {σ : Type*} (P : MvPolynomial σ ℤ)
    (n : ℕ) {a b : σ → ℤ} (h : ∀ i, a i ≡ b i [ZMOD (n : ℤ)]) :
    P.eval a ≡ P.eval b [ZMOD (n : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  let f := Int.castRingHom (ZMod n)
  have he (u : σ → ℤ) : ((P.eval u : ℤ) : ZMod n) =
      P.eval₂ f (fun i => (u i : ZMod n)) := by
    exact MvPolynomial.eval₂_comp (Int.castRingHom (ZMod n)) u P
  have hp : (fun i => (a i : ZMod n)) = fun i => (b i : ZMod n) :=
    funext (fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i))
  rw [he, he, hp]





/-- Finitely many inverse coordinates with fresh pole residues can all be
excluded on one affine progression inside the prescribed congruence class.
The progression still has no fixed common prime divisor of the test values. -/
theorem _root_.solution {σ ι κ : Type*}
    (branches : Finset ι) (H : κ → MvPolynomial σ ℤ)
    (num den : ι → MvPolynomial σ ℤ) (s₀ : σ → ℤ) (N : ℕ) (hN : N ≠ 0)
    (hbase : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ (H j).eval s₀)
    (hlocal : ∀ b ∈ branches, ∀ m : ℕ, m ≠ 0 → ∃ (p : ℕ) (r : σ → ℤ) (j : κ),
      p.Prime ∧ ¬ p ∣ m ∧ (p : ℤ) ∣ (den b).eval r ∧
        ¬ (p : ℤ) ∣ (num b).eval r ∧ ¬ (p : ℤ) ∣ (H j).eval r) :
    ∃ (M : ℕ) (r : σ → ℤ), M ≠ 0 ∧ N ∣ M ∧
      (∀ i, r i ≡ s₀ i [ZMOD (N : ℤ)]) ∧
      (∀ p : ℕ, p.Prime → ∃ t : σ → ℤ, ∃ j,
        ¬ (p : ℤ) ∣ (H j).eval (fun i => r i + (M : ℤ)*t i)) ∧
      ∀ (t : σ → ℤ) b, b ∈ branches →
        ¬ ∃ u : ℤ, (num b).eval (fun i => r i + (M : ℤ)*t i) =
          (den b).eval (fun i => r i + (M : ℤ)*t i)*u := by
  refine progression_avoids_of_fresh_residues branches H
    (fun b s => ∃ u : ℤ, (num b).eval s = (den b).eval s*u) s₀ s₀ N hN hbase
    (fun p hp _ => hbase p hp) ?_
  intro b hb m hm
  obtain ⟨p,a,j,hp,hfresh,hden,hnum,hj⟩ := hlocal b hb m hm
  refine ⟨p,a,j,hp,hfresh,hj,fun s hpt => ?_⟩
  have hd := eval_modEq_of_point_modEq (den b) p hpt
  have hn := eval_modEq_of_point_modEq (num b) p hpt
  exact no_integral_coordinate_at_pole
    (Int.modEq_zero_iff_dvd.mp (hd.trans hden.modEq_zero_int))
    (fun h => hnum (Int.modEq_zero_iff_dvd.mp (hn.symm.trans h.modEq_zero_int)))



end FourCubes.Minimum

end
