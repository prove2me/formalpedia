-- Prove2me | solution 1 for HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_certified_denominators_are_legal
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-02T04:53:29.031809+00:00
-- url     : https://prove2.me/submissions/e6bb14a9-7f8a-47a2-acc7-db5735cdde5c

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character

set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial


/-!
# The twenty-four certified denominators are legal denominators

The parent HodgeComputer.CycleQ2.normalChart_character_zero_degree_three
(https://prove2.me/theorems/127a2775-eb46-4bc2-ba17-a4373cc73077) asks for a triple
(S, W, Q) with

  S not equal to 0,  S homogeneous of degree 3,  total degree of S equal to 3,
  gcd(F, S) equal to 1,  character of S equal to 0.

Two published certificate records refute the parent for twenty-four particular
denominators: the ten stratum points S_i = sum over k not equal to i of m_k of

  HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_all_but_one_impossible_complete
  (https://prove2.me/theorems/d6ea2bae-7c19-5545-a2fb-c136b8ce13df)

and the fourteen structured instances of

  HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_structured_impossible
  (https://prove2.me/theorems/2d117452-dcc3-5f8e-80d1-7957fa27e6cb).

This file shows that every one of those twenty-four denominators satisfies every
*local* legality condition of the parent: it is nonzero, homogeneous of degree 3,
of total degree 3 and of sixth-root character 0.  So the refutations are tight --
they hit the admissible part of the search space, not a degenerate corner of it.

The coprimality IsRelPrime F S is deliberately left out: Mathlib has no
unique-factorisation instance for MvPolynomial, and the coprimality half is still
open (see the published record
HodgeComputer.CycleQ2.normalChart_degree_three_monomials_are_legal_modulo_coprimality,
which proves the same four conditions for the ten monomials themselves).
-/

/-- The sixth-root character of the monomial with exponent vector v. -/
def monCharacter (v : Fin 6 →₀ ℕ) : ZMod 6 :=
  (Finsupp.weight (R := ℕ) sixthRootWeight v : ZMod 6)

lemma isCharacter_iff {χ : ZMod 6} {φ : AmbientPoly 5} :
    IsCharacter χ φ ↔ ∀ ⦃v : Fin 6 →₀ ℕ⦄, coeff v φ ≠ 0 → monCharacter v = χ := Iff.rfl

lemma monCharacter_add (d e : Fin 6 →₀ ℕ) :
    monCharacter (d + e) = monCharacter d + monCharacter e := by
  have h : Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight (d + e)
      = Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight d
        + Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight e :=
    (Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight).map_add d e
  simp only [monCharacter]
  rw [h, Nat.cast_add]

lemma monCharacter_single (i : Fin 6) (a : ℕ) :
    monCharacter (Finsupp.single i a) = (a : ZMod 6) * (sixthRootWeight i : ZMod 6) := by
  have h := Finsupp.weight_single (M := ℕ) (R := ℕ) sixthRootWeight i a
  simp only [monCharacter] at h ⊢
  rw [h]
  simp
/-- The degree of the monomial X0^3. -/
lemma mono_deg_0 : (Finsupp.single (0 : Fin 6) 3).degree = 3 := by
  simp [Finsupp.degree_eq_sum, Finsupp.single_apply]

/-- The sixth-root character of the monomial X0^3. -/
lemma mono_char_0 : monCharacter (Finsupp.single (0 : Fin 6) 3) = 0 := by
  rw [monCharacter_single]
  decide

/-- The monomial X0^3 is homogeneous of degree 3, whatever its coefficient. -/
lemma mono_hom_0 (r : ℂ) : (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) r).IsHomogeneous 3 :=
  MvPolynomial.isHomogeneous_monomial r mono_deg_0

/-- The degree of the monomial X0^2 X4. -/
lemma mono_deg_1 : (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1).degree = 3 := by
  simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]

/-- The sixth-root character of the monomial X0^2 X4. -/
lemma mono_char_1 : monCharacter (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) = 0 := by
  rw [monCharacter_add, monCharacter_single, monCharacter_single]
  decide

/-- The monomial X0^2 X4 is homogeneous of degree 3, whatever its coefficient. -/
lemma mono_hom_1 (r : ℂ) : (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) r).IsHomogeneous 3 :=
  MvPolynomial.isHomogeneous_monomial r mono_deg_1

/-- The degree of the monomial X0 X1 X3. -/
lemma mono_deg_2 : (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1).degree = 3 := by
  simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]

/-- The sixth-root character of the monomial X0 X1 X3. -/
lemma mono_char_2 : monCharacter (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) = 0 := by
  rw [monCharacter_add, monCharacter_add, monCharacter_single, monCharacter_single, monCharacter_single]
  decide

/-- The monomial X0 X1 X3 is homogeneous of degree 3, whatever its coefficient. -/
lemma mono_hom_2 (r : ℂ) : (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) r).IsHomogeneous 3 :=
  MvPolynomial.isHomogeneous_monomial r mono_deg_2

/-- The degree of the monomial X0 X3 X5. -/
lemma mono_deg_3 : (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1).degree = 3 := by
  simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]

/-- The sixth-root character of the monomial X0 X3 X5. -/
lemma mono_char_3 : monCharacter (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) = 0 := by
  rw [monCharacter_add, monCharacter_add, monCharacter_single, monCharacter_single, monCharacter_single]
  decide

/-- The monomial X0 X3 X5 is homogeneous of degree 3, whatever its coefficient. -/
lemma mono_hom_3 (r : ℂ) : (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) r).IsHomogeneous 3 :=
  MvPolynomial.isHomogeneous_monomial r mono_deg_3

/-- The degree of the monomial X0 X4^2. -/
lemma mono_deg_4 : (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2).degree = 3 := by
  simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]

/-- The sixth-root character of the monomial X0 X4^2. -/
lemma mono_char_4 : monCharacter (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) = 0 := by
  rw [monCharacter_add, monCharacter_single, monCharacter_single]
  decide

/-- The monomial X0 X4^2 is homogeneous of degree 3, whatever its coefficient. -/
lemma mono_hom_4 (r : ℂ) : (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) r).IsHomogeneous 3 :=
  MvPolynomial.isHomogeneous_monomial r mono_deg_4

/-- The degree of the monomial X1 X3 X4. -/
lemma mono_deg_5 : (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1).degree = 3 := by
  simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]

/-- The sixth-root character of the monomial X1 X3 X4. -/
lemma mono_char_5 : monCharacter (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) = 0 := by
  rw [monCharacter_add, monCharacter_add, monCharacter_single, monCharacter_single, monCharacter_single]
  decide

/-- The monomial X1 X3 X4 is homogeneous of degree 3, whatever its coefficient. -/
lemma mono_hom_5 (r : ℂ) : (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) r).IsHomogeneous 3 :=
  MvPolynomial.isHomogeneous_monomial r mono_deg_5

/-- The degree of the monomial X2^3. -/
lemma mono_deg_6 : (Finsupp.single (2 : Fin 6) 3).degree = 3 := by
  simp [Finsupp.degree_eq_sum, Finsupp.single_apply]

/-- The sixth-root character of the monomial X2^3. -/
lemma mono_char_6 : monCharacter (Finsupp.single (2 : Fin 6) 3) = 0 := by
  rw [monCharacter_single]
  decide

/-- The monomial X2^3 is homogeneous of degree 3, whatever its coefficient. -/
lemma mono_hom_6 (r : ℂ) : (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) r).IsHomogeneous 3 :=
  MvPolynomial.isHomogeneous_monomial r mono_deg_6

/-- The degree of the monomial X2 X3^2. -/
lemma mono_deg_7 : (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2).degree = 3 := by
  simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]

/-- The sixth-root character of the monomial X2 X3^2. -/
lemma mono_char_7 : monCharacter (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) = 0 := by
  rw [monCharacter_add, monCharacter_single, monCharacter_single]
  decide

/-- The monomial X2 X3^2 is homogeneous of degree 3, whatever its coefficient. -/
lemma mono_hom_7 (r : ℂ) : (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) r).IsHomogeneous 3 :=
  MvPolynomial.isHomogeneous_monomial r mono_deg_7

/-- The degree of the monomial X3 X4 X5. -/
lemma mono_deg_8 : (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1).degree = 3 := by
  simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]

/-- The sixth-root character of the monomial X3 X4 X5. -/
lemma mono_char_8 : monCharacter (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) = 0 := by
  rw [monCharacter_add, monCharacter_add, monCharacter_single, monCharacter_single, monCharacter_single]
  decide

/-- The monomial X3 X4 X5 is homogeneous of degree 3, whatever its coefficient. -/
lemma mono_hom_8 (r : ℂ) : (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) r).IsHomogeneous 3 :=
  MvPolynomial.isHomogeneous_monomial r mono_deg_8

/-- The degree of the monomial X4^3. -/
lemma mono_deg_9 : (Finsupp.single (4 : Fin 6) 3).degree = 3 := by
  simp [Finsupp.degree_eq_sum, Finsupp.single_apply]

/-- The sixth-root character of the monomial X4^3. -/
lemma mono_char_9 : monCharacter (Finsupp.single (4 : Fin 6) 3) = 0 := by
  rw [monCharacter_single]
  decide

/-- The monomial X4^3 is homogeneous of degree 3, whatever its coefficient. -/
lemma mono_hom_9 (r : ℂ) : (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) r).IsHomogeneous 3 :=
  MvPolynomial.isHomogeneous_monomial r mono_deg_9
/-- The exponent vectors of X0^3 and X0^2 X4 differ. -/
lemma mono_exp_ne_0_1 : ¬ ((Finsupp.single (0 : Fin 6) 3) = (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^3 and X0 X1 X3 differ. -/
lemma mono_exp_ne_0_2 : ¬ ((Finsupp.single (0 : Fin 6) 3) = (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^3 and X0 X3 X5 differ. -/
lemma mono_exp_ne_0_3 : ¬ ((Finsupp.single (0 : Fin 6) 3) = (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^3 and X0 X4^2 differ. -/
lemma mono_exp_ne_0_4 : ¬ ((Finsupp.single (0 : Fin 6) 3) = (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^3 and X1 X3 X4 differ. -/
lemma mono_exp_ne_0_5 : ¬ ((Finsupp.single (0 : Fin 6) 3) = (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^3 and X2^3 differ. -/
lemma mono_exp_ne_0_6 : ¬ ((Finsupp.single (0 : Fin 6) 3) = (Finsupp.single (2 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^3 and X2 X3^2 differ. -/
lemma mono_exp_ne_0_7 : ¬ ((Finsupp.single (0 : Fin 6) 3) = (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^3 and X3 X4 X5 differ. -/
lemma mono_exp_ne_0_8 : ¬ ((Finsupp.single (0 : Fin 6) 3) = (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^3 and X4^3 differ. -/
lemma mono_exp_ne_0_9 : ¬ ((Finsupp.single (0 : Fin 6) 3) = (Finsupp.single (4 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^2 X4 and X0 X1 X3 differ. -/
lemma mono_exp_ne_1_2 : ¬ ((Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^2 X4 and X0 X3 X5 differ. -/
lemma mono_exp_ne_1_3 : ¬ ((Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^2 X4 and X0 X4^2 differ. -/
lemma mono_exp_ne_1_4 : ¬ ((Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^2 X4 and X1 X3 X4 differ. -/
lemma mono_exp_ne_1_5 : ¬ ((Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^2 X4 and X2^3 differ. -/
lemma mono_exp_ne_1_6 : ¬ ((Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (2 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^2 X4 and X2 X3^2 differ. -/
lemma mono_exp_ne_1_7 : ¬ ((Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^2 X4 and X3 X4 X5 differ. -/
lemma mono_exp_ne_1_8 : ¬ ((Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0^2 X4 and X4^3 differ. -/
lemma mono_exp_ne_1_9 : ¬ ((Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (4 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X1 X3 and X0 X3 X5 differ. -/
lemma mono_exp_ne_2_3 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) = (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (1 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X1 X3 and X0 X4^2 differ. -/
lemma mono_exp_ne_2_4 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) = (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (1 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X1 X3 and X1 X3 X4 differ. -/
lemma mono_exp_ne_2_5 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) = (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X1 X3 and X2^3 differ. -/
lemma mono_exp_ne_2_6 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) = (Finsupp.single (2 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X1 X3 and X2 X3^2 differ. -/
lemma mono_exp_ne_2_7 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) = (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X1 X3 and X3 X4 X5 differ. -/
lemma mono_exp_ne_2_8 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) = (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X1 X3 and X4^3 differ. -/
lemma mono_exp_ne_2_9 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) = (Finsupp.single (4 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X3 X5 and X0 X4^2 differ. -/
lemma mono_exp_ne_3_4 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) = (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (3 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X3 X5 and X1 X3 X4 differ. -/
lemma mono_exp_ne_3_5 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) = (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X3 X5 and X2^3 differ. -/
lemma mono_exp_ne_3_6 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) = (Finsupp.single (2 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X3 X5 and X2 X3^2 differ. -/
lemma mono_exp_ne_3_7 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) = (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X3 X5 and X3 X4 X5 differ. -/
lemma mono_exp_ne_3_8 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) = (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X3 X5 and X4^3 differ. -/
lemma mono_exp_ne_3_9 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) = (Finsupp.single (4 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X4^2 and X1 X3 X4 differ. -/
lemma mono_exp_ne_4_5 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) = (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X4^2 and X2^3 differ. -/
lemma mono_exp_ne_4_6 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) = (Finsupp.single (2 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X4^2 and X2 X3^2 differ. -/
lemma mono_exp_ne_4_7 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) = (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X4^2 and X3 X4 X5 differ. -/
lemma mono_exp_ne_4_8 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) = (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X0 X4^2 and X4^3 differ. -/
lemma mono_exp_ne_4_9 : ¬ ((Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) = (Finsupp.single (4 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (0 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X1 X3 X4 and X2^3 differ. -/
lemma mono_exp_ne_5_6 : ¬ ((Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (2 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (1 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X1 X3 X4 and X2 X3^2 differ. -/
lemma mono_exp_ne_5_7 : ¬ ((Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (1 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X1 X3 X4 and X3 X4 X5 differ. -/
lemma mono_exp_ne_5_8 : ¬ ((Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (1 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X1 X3 X4 and X4^3 differ. -/
lemma mono_exp_ne_5_9 : ¬ ((Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) = (Finsupp.single (4 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (1 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X2^3 and X2 X3^2 differ. -/
lemma mono_exp_ne_6_7 : ¬ ((Finsupp.single (2 : Fin 6) 3) = (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (2 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X2^3 and X3 X4 X5 differ. -/
lemma mono_exp_ne_6_8 : ¬ ((Finsupp.single (2 : Fin 6) 3) = (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (2 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X2^3 and X4^3 differ. -/
lemma mono_exp_ne_6_9 : ¬ ((Finsupp.single (2 : Fin 6) 3) = (Finsupp.single (4 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (2 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X2 X3^2 and X3 X4 X5 differ. -/
lemma mono_exp_ne_7_8 : ¬ ((Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) = (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (2 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X2 X3^2 and X4^3 differ. -/
lemma mono_exp_ne_7_9 : ¬ ((Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) = (Finsupp.single (4 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (2 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh

/-- The exponent vectors of X3 X4 X5 and X4^3 differ. -/
lemma mono_exp_ne_8_9 : ¬ ((Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) = (Finsupp.single (4 : Fin 6) 3)) := by
  intro h
  have hh := congrArg (fun f : Fin 6 →₀ ℕ => f (3 : Fin 6)) h
  simp [Finsupp.add_apply, Finsupp.single_apply] at hh
/-- The X-power form of the monomial X0^3 equals its monomial form. -/
lemma conv_0 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ)) = MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) := by
  simp [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_pow]

/-- The X-power form of the monomial X0^2 X4 equals its monomial form. -/
lemma conv_1 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6))) = MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) := by
  simp [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_pow]

/-- The X-power form of the monomial X0 X1 X3 equals its monomial form. -/
lemma conv_2 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6))) = MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) := by
  simp [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_pow]

/-- The X-power form of the monomial X0 X3 X5 equals its monomial form. -/
lemma conv_3 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))) = MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) := by
  simp [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_pow]

/-- The X-power form of the monomial X0 X4^2 equals its monomial form. -/
lemma conv_4 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ)) = MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) := by
  simp [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_pow]

/-- The X-power form of the monomial X1 X3 X4 equals its monomial form. -/
lemma conv_5 : ((MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6))) = MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) := by
  simp [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_pow]

/-- The X-power form of the monomial X2^3 equals its monomial form. -/
lemma conv_6 : ((MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ)) = MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) := by
  simp [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_pow]

/-- The X-power form of the monomial X2 X3^2 equals its monomial form. -/
lemma conv_7 : ((MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ)) = MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) := by
  simp [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_pow]

/-- The X-power form of the monomial X3 X4 X5 equals its monomial form. -/
lemma conv_8 : ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))) = MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) := by
  simp [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_pow]

/-- The X-power form of the monomial X4^3 equals its monomial form. -/
lemma conv_9 : ((MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) = MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) := by
  simp [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_pow]

/-- The L3 stratum point S_0 is a legal denominator, up to the coprimality. -/
lemma legal_1 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_1, conv_2, conv_3, conv_4, conv_5, conv_6, conv_7, conv_8, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((((((mono_hom_1 (1 : ℂ)).add (mono_hom_2 (1 : ℂ))).add (mono_hom_3 (1 : ℂ))).add (mono_hom_4 (1 : ℂ))).add (mono_hom_5 (1 : ℂ))).add (mono_hom_6 (1 : ℂ))).add (mono_hom_7 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_1_2 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_1_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_1_4 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_1_5 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_1_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_1_7 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_1_8 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_1_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_5
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk6
        simp at hk6
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk7
        simp at hk7
      rw [heq]
      exact mono_char_7
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk8
        simp at hk8
      rw [heq]
      exact mono_char_8
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk9
        simp at hk9
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L3 stratum point S_1 is a legal denominator, up to the coprimality. -/
lemma legal_2 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_2, conv_3, conv_4, conv_5, conv_6, conv_7, conv_8, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((((((mono_hom_0 (1 : ℂ)).add (mono_hom_2 (1 : ℂ))).add (mono_hom_3 (1 : ℂ))).add (mono_hom_4 (1 : ℂ))).add (mono_hom_5 (1 : ℂ))).add (mono_hom_6 (1 : ℂ))).add (mono_hom_7 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_2 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_4 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_5 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_7 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_8 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_5
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk6
        simp at hk6
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk7
        simp at hk7
      rw [heq]
      exact mono_char_7
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk8
        simp at hk8
      rw [heq]
      exact mono_char_8
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk9
        simp at hk9
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L3 stratum point S_2 is a legal denominator, up to the coprimality. -/
lemma legal_3 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_1, conv_3, conv_4, conv_5, conv_6, conv_7, conv_8, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((((((mono_hom_0 (1 : ℂ)).add (mono_hom_1 (1 : ℂ))).add (mono_hom_3 (1 : ℂ))).add (mono_hom_4 (1 : ℂ))).add (mono_hom_5 (1 : ℂ))).add (mono_hom_6 (1 : ℂ))).add (mono_hom_7 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_1 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_4 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_5 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_7 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_8 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_5
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk6
        simp at hk6
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk7
        simp at hk7
      rw [heq]
      exact mono_char_7
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk8
        simp at hk8
      rw [heq]
      exact mono_char_8
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk9
        simp at hk9
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L3 stratum point S_3 is a legal denominator, up to the coprimality. -/
lemma legal_4 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_1, conv_2, conv_4, conv_5, conv_6, conv_7, conv_8, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((((((mono_hom_0 (1 : ℂ)).add (mono_hom_1 (1 : ℂ))).add (mono_hom_2 (1 : ℂ))).add (mono_hom_4 (1 : ℂ))).add (mono_hom_5 (1 : ℂ))).add (mono_hom_6 (1 : ℂ))).add (mono_hom_7 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_1 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_2 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_4 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_5 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_7 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_8 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_5
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk6
        simp at hk6
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk7
        simp at hk7
      rw [heq]
      exact mono_char_7
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk8
        simp at hk8
      rw [heq]
      exact mono_char_8
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk9
        simp at hk9
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L3 stratum point S_4 is a legal denominator, up to the coprimality. -/
lemma legal_5 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_1, conv_2, conv_3, conv_5, conv_6, conv_7, conv_8, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((((((mono_hom_0 (1 : ℂ)).add (mono_hom_1 (1 : ℂ))).add (mono_hom_2 (1 : ℂ))).add (mono_hom_3 (1 : ℂ))).add (mono_hom_5 (1 : ℂ))).add (mono_hom_6 (1 : ℂ))).add (mono_hom_7 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_1 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_2 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_5 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_7 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_8 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_5
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk6
        simp at hk6
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk7
        simp at hk7
      rw [heq]
      exact mono_char_7
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk8
        simp at hk8
      rw [heq]
      exact mono_char_8
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk9
        simp at hk9
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L3 stratum point S_5 is a legal denominator, up to the coprimality. -/
lemma legal_6 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_1, conv_2, conv_3, conv_4, conv_6, conv_7, conv_8, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((((((mono_hom_0 (1 : ℂ)).add (mono_hom_1 (1 : ℂ))).add (mono_hom_2 (1 : ℂ))).add (mono_hom_3 (1 : ℂ))).add (mono_hom_4 (1 : ℂ))).add (mono_hom_6 (1 : ℂ))).add (mono_hom_7 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_1 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_2 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_4 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_7 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_8 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk6
        simp at hk6
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk7
        simp at hk7
      rw [heq]
      exact mono_char_7
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk8
        simp at hk8
      rw [heq]
      exact mono_char_8
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk9
        simp at hk9
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L3 stratum point S_6 is a legal denominator, up to the coprimality. -/
lemma legal_7 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_1, conv_2, conv_3, conv_4, conv_5, conv_7, conv_8, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((((((mono_hom_0 (1 : ℂ)).add (mono_hom_1 (1 : ℂ))).add (mono_hom_2 (1 : ℂ))).add (mono_hom_3 (1 : ℂ))).add (mono_hom_4 (1 : ℂ))).add (mono_hom_5 (1 : ℂ))).add (mono_hom_7 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_1 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_2 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_4 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_5 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_7 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_8 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk6
        simp at hk6
      rw [heq]
      exact mono_char_5
    · have heq : e = Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk7
        simp at hk7
      rw [heq]
      exact mono_char_7
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk8
        simp at hk8
      rw [heq]
      exact mono_char_8
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk9
        simp at hk9
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L3 stratum point S_7 is a legal denominator, up to the coprimality. -/
lemma legal_8 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_1, conv_2, conv_3, conv_4, conv_5, conv_6, conv_8, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((((((mono_hom_0 (1 : ℂ)).add (mono_hom_1 (1 : ℂ))).add (mono_hom_2 (1 : ℂ))).add (mono_hom_3 (1 : ℂ))).add (mono_hom_4 (1 : ℂ))).add (mono_hom_5 (1 : ℂ))).add (mono_hom_6 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_1 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_2 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_4 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_5 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_8 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk6
        simp at hk6
      rw [heq]
      exact mono_char_5
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk7
        simp at hk7
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk8
        simp at hk8
      rw [heq]
      exact mono_char_8
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk9
        simp at hk9
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L3 stratum point S_8 is a legal denominator, up to the coprimality. -/
lemma legal_9 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_1, conv_2, conv_3, conv_4, conv_5, conv_6, conv_7, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((((((mono_hom_0 (1 : ℂ)).add (mono_hom_1 (1 : ℂ))).add (mono_hom_2 (1 : ℂ))).add (mono_hom_3 (1 : ℂ))).add (mono_hom_4 (1 : ℂ))).add (mono_hom_5 (1 : ℂ))).add (mono_hom_6 (1 : ℂ))).add (mono_hom_7 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_1 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_2 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_4 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_5 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_7 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk6
        simp at hk6
      rw [heq]
      exact mono_char_5
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk7
        simp at hk7
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk8
        simp at hk8
      rw [heq]
      exact mono_char_7
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk9
        simp at hk9
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L3 stratum point S_9 is a legal denominator, up to the coprimality. -/
lemma legal_10 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))) := by
  rw [conv_0, conv_1, conv_2, conv_3, conv_4, conv_5, conv_6, conv_7, conv_8]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((((((mono_hom_0 (1 : ℂ)).add (mono_hom_1 (1 : ℂ))).add (mono_hom_2 (1 : ℂ))).add (mono_hom_3 (1 : ℂ))).add (mono_hom_4 (1 : ℂ))).add (mono_hom_5 (1 : ℂ))).add (mono_hom_6 (1 : ℂ))).add (mono_hom_7 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_1 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_2 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_4 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_5 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_7 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_8 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk6
        simp at hk6
      rw [heq]
      exact mono_char_5
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk7
        simp at hk7
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk8
        simp at hk8
      rw [heq]
      exact mono_char_7
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk9
        simp at hk9
      rw [heq]
      exact mono_char_8
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 1 is a legal denominator, up to the coprimality. -/
lemma legal_11 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_6, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((mono_hom_0 (1 : ℂ)).add (mono_hom_6 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 2 is a legal denominator, up to the coprimality. -/
lemma legal_12 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_4, conv_6, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact (((mono_hom_0 (1 : ℂ)).add (mono_hom_4 (1 : ℂ))).add (mono_hom_6 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_4 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 3 is a legal denominator, up to the coprimality. -/
lemma legal_13 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_1, conv_4, conv_6, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((mono_hom_0 (1 : ℂ)).add (mono_hom_1 (1 : ℂ))).add (mono_hom_4 (1 : ℂ))).add (mono_hom_6 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_1 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_4 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 4 is a legal denominator, up to the coprimality. -/
lemma legal_14 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((mono_hom_0 (1 : ℂ)).add (mono_hom_6 (2 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 5 is a legal denominator, up to the coprimality. -/
lemma legal_15 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6))) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6))).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6))).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6))) := by
  rw [conv_2, conv_5]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact (mono_hom_2 (1 : ℂ)).add (mono_hom_5 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_2_5 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2] at he
      simp at he
    rcases hsplit with hk1 | hk2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_5
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 6 is a legal denominator, up to the coprimality. -/
lemma legal_16 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))) := by
  rw [conv_1, conv_3, conv_8]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((mono_hom_1 (1 : ℂ)).add (mono_hom_3 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_1_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_1_8 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_8
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 7 is a legal denominator, up to the coprimality. -/
lemma legal_17 : ((MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ)) := by
  rw [conv_6, conv_7]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact (mono_hom_6 (1 : ℂ)).add (mono_hom_7 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (2 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_6_7 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2] at he
      simp at he
    rcases hsplit with hk1 | hk2
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_7
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 8 is a legal denominator, up to the coprimality. -/
lemma legal_18 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6))) := by
  rw [conv_0, conv_2, conv_3, conv_8]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact (((mono_hom_0 (1 : ℂ)).add (mono_hom_2 (1 : ℂ))).add (mono_hom_3 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_2 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_8 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_8
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 9 is a legal denominator, up to the coprimality. -/
lemma legal_19 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6))) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6))).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6))).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6))) := by
  rw [conv_4, conv_5]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact (mono_hom_4 (1 : ℂ)).add (mono_hom_5 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_4_5 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2] at he
      simp at he
    rcases hsplit with hk1 | hk2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_4
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_5
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 10 is a legal denominator, up to the coprimality. -/
lemma legal_20 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ)) := by
  rw [conv_0, conv_1, conv_2, conv_3, conv_4]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((mono_hom_0 (1 : ℂ)).add (mono_hom_1 (1 : ℂ))).add (mono_hom_2 (1 : ℂ))).add (mono_hom_3 (1 : ℂ))).add (mono_hom_4 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_1 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_2 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_3 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_4 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (0 : Fin 6) 2 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_1
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_2
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_3
    · have heq : e = Finsupp.single (0 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_4
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 11 is a legal denominator, up to the coprimality. -/
lemma legal_21 : ((MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_5, conv_6, conv_7, conv_8, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact ((((mono_hom_5 (1 : ℂ)).add (mono_hom_6 (1 : ℂ))).add (mono_hom_7 (1 : ℂ))).add (mono_hom_8 (1 : ℂ))).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_5_6 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_5_7 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_5_8 h.symm)), MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_5_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2] at he
      simp at he
    rcases hsplit with hk1 | hk2 | hk3 | hk4 | hk5
    · have heq : e = Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_5
    · have heq : e = Finsupp.single (2 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_6
    · have heq : e = Finsupp.single (2 : Fin 6) 1 + Finsupp.single (3 : Fin 6) 2 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk3
        simp at hk3
      rw [heq]
      exact mono_char_7
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk4
        simp at hk4
      rw [heq]
      exact mono_char_8
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk5
        simp at hk5
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 12 is a legal denominator, up to the coprimality. -/
lemma legal_22 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_0, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact (mono_hom_0 (1 : ℂ)).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2] at he
      simp at he
    rcases hsplit with hk1 | hk2
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 13 is a legal denominator, up to the coprimality. -/
lemma legal_23 : ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5)) := by
  rw [conv_0]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact (mono_hom_0 (1 : ℂ)).add (mono_hom_9 (2 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (0 : Fin 6) 3) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_0_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (0 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2] at he
      simp at he
    rcases hsplit with hk1 | hk2
    · have heq : e = Finsupp.single (0 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_0
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- The L4 structured instance 14 is a legal denominator, up to the coprimality. -/
lemma legal_24 : ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ≠ 0 ∧ ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).IsHomogeneous 3 ∧ ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)).totalDegree = 3 ∧
    IsCharacter 0 ((MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) := by
  rw [conv_8, conv_9]
  have hhom : ((MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).IsHomogeneous 3 := by
    exact (mono_hom_8 (1 : ℂ)).add (mono_hom_9 (1 : ℂ))
  have hne : ((MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : AmbientPoly 5 => coeff (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) p) hz
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_neg ((by intro h; exact mono_exp_ne_8_9 h.symm)), MvPolynomial.coeff_zero] at hh
    simp at hh
  have htd : ((MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)).totalDegree = 3 := hhom.totalDegree hne
  have hchar : IsCharacter 0 ((MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5)) := by
    rw [isCharacter_iff]
    intro e he
    have hsplit : coeff e (MvPolynomial.monomial (Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1) (1 : ℂ) : AmbientPoly 5) ≠ 0 ∨ coeff e (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.coeff_add] at he
      simp only [hcon.1, hcon.2] at he
      simp at he
    rcases hsplit with hk1 | hk2
    · have heq : e = Finsupp.single (3 : Fin 6) 1 + Finsupp.single (4 : Fin 6) 1 + Finsupp.single (5 : Fin 6) 1 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk1
        simp at hk1
      rw [heq]
      exact mono_char_8
    · have heq : e = Finsupp.single (4 : Fin 6) 3 := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne h.symm)] at hk2
        simp at hk2
      rw [heq]
      exact mono_char_9
  exact ⟨hne, hhom, htd, hchar⟩

/-- Every one of the twenty-four certified denominators is a legal denominator of
the parent, up to the coprimality condition. -/
theorem solution :
    ∀ (S : AmbientPoly 5),
      (        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.monomial (Finsupp.single (2 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) ∨
        S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨
        S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.monomial (Finsupp.single (4 : Fin 6) 3) (2 : ℂ) : AmbientPoly 5) ∨
        S = (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) →
      (S ≠ 0 ∧
        S.IsHomogeneous 3 ∧
        S.totalDegree = 3 ∧
        IsCharacter 0 S) := by
  intro S hS
  rcases hS with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24
  · subst h1
    exact legal_1
  · subst h2
    exact legal_2
  · subst h3
    exact legal_3
  · subst h4
    exact legal_4
  · subst h5
    exact legal_5
  · subst h6
    exact legal_6
  · subst h7
    exact legal_7
  · subst h8
    exact legal_8
  · subst h9
    exact legal_9
  · subst h10
    exact legal_10
  · subst h11
    exact legal_11
  · subst h12
    exact legal_12
  · subst h13
    exact legal_13
  · subst h14
    exact legal_14
  · subst h15
    exact legal_15
  · subst h16
    exact legal_16
  · subst h17
    exact legal_17
  · subst h18
    exact legal_18
  · subst h19
    exact legal_19
  · subst h20
    exact legal_20
  · subst h21
    exact legal_21
  · subst h22
    exact legal_22
  · subst h23
    exact legal_23
  · subst h24
    exact legal_24


#print axioms solution
