-- Prove2me | solution 1 for FourCubes.Minimum.coprime_large_prime_tail_of_no_common_factor
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:03:17.282514+00:00
-- url     : https://prove2.me/submissions/cf881763-52bf-4cbb-aeb2-25df556fd2bb

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.ScaleRoots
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity
import Definitions.hex_04.hex_04.Def_FourCubesMinimum_FourCubes_MinimumCoprimeSieve
import Definitions.hex_b1.hex_40.Def_FourCubesMinimum_FourCubes_MinimumCoprimeCertificate
import Theorems.hex_ad.hex_bf.Thm_FourCubes_Minimum_coprime_local_loss_of_no_common_factor
import Theorems.hex_ad.hex_33.Thm_FourCubes_Minimum_count_moderate_primes_le
import Theorems.hex_d1.hex_69.Thm_FourCubes_Minimum_count_very_large_primes_le

set_option autoImplicit false


section


namespace FourCubes.Minimum

open MvPolynomial



private theorem minimum_integer_box_card (N : ℕ) : (minimumIntegerBox N).card = (2*N+1)^15 := by
  classical
  have h : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2*N+1 := by
    rw [Int.card_Icc]
    omega
  simp [minimumIntegerBox, h, Fintype.card_sum]










































end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial IntegerBoxSieve













/-- Large-prime tails vanish for every tuple with no common nonconstant
rational factor. -/
theorem _root_.solution
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (hzero : H 0 ≠ 0)
    (hcoprime : ∀ d : MinimumOrdinaryPolynomial,
      (∀ j, d ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit d) :
    CoprimeLargePrimeTail H := by
  classical
  obtain ⟨C,hC,hc⟩ := coprime_local_loss_of_no_common_factor H hzero hcoprime
  obtain ⟨D,N₁,hD⟩ := count_very_large_primes_le H hzero hcoprime
  intro ε hε
  obtain ⟨b,hb⟩ := exists_nat_gt (2^15*C/(ε/2))
  obtain ⟨n,hn⟩ := exists_nat_gt ((D : ℚ)/(ε/2))
  let M := max 1 b
  refine ⟨M,max N₁ n,fun N hN => ?_⟩
  have hM : 0 < M := Nat.zero_lt_succ 0 |>.trans_le (le_max_left _ _)
  have hb' : 2^15*C/M ≤ ε/2 := by
    have hm : (0 : ℚ) < M := by exact_mod_cast hM
    have hbM : 2^15*C/(ε/2) ≤ M := hb.le.trans (by exact_mod_cast le_max_right 1 b)
    exact (div_le_iff₀ hm).mpr (by
      have := (div_le_iff₀ (by positivity : (0 : ℚ) < ε/2)).mp hbM
      linarith)
  have hL : (D : ℚ)/(ε/2) ≤ (2*N+1 : ℕ) := hn.le.trans (by
    exact_mod_cast (show n ≤ 2*N+1 from (le_max_right _ _).trans (hN.trans (by omega))))
  have hDQ : (D : ℚ) ≤ (ε/2)*(2*N+1 : ℕ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℚ) < ε/2)).mp hL
    simpa only [mul_comm] using this
  let Med (s : TestVariable → ℤ) := ∃ p : ℕ, M < p ∧ p ≤ 2*N+1 ∧ p.Prime ∧
    ∀ j, (p : ℤ) ∣ (H j).eval s
  let Large (s : TestVariable → ℤ) := ∃ p : ℕ, 2*N+1 < p ∧ p.Prime ∧
    ∀ j, (p : ℤ) ∣ (H j).eval s
  let Tail (s : TestVariable → ℤ) := ∃ p : ℕ, M < p ∧ p.Prime ∧
    ∀ j, (p : ℤ) ∣ (H j).eval s
  have hmed : (minimumBoxCount Med N : ℚ) ≤ (ε/2)*(minimumIntegerBox N).card :=
    (count_moderate_primes_le H C hC hc M N hM).trans (mul_le_mul_of_nonneg_right hb' (by positivity))
  have hlarge : (minimumBoxCount Large N : ℚ) ≤ (ε/2)*(minimumIntegerBox N).card := by
    have h₁ : (minimumBoxCount Large N : ℚ) ≤ (D : ℚ)*((2*N+1 : ℕ) : ℚ)^14 := by
      exact_mod_cast hD N ((le_max_left _ _).trans hN)
    rw [minimum_integer_box_card,Nat.cast_pow]
    refine h₁.trans ?_
    calc
      _ ≤ ((ε/2)*(2*N+1 : ℕ))*((2*N+1 : ℕ) : ℚ)^14 := mul_le_mul_of_nonneg_right hDQ (by positivity)
      _ = _ := by ring
  have hsplit : minimumBoxCount Tail N ≤ minimumBoxCount Med N + minimumBoxCount Large N := by
    unfold minimumBoxCount
    refine (Finset.card_le_card
      (show @Finset.filter _ Tail (Classical.decPred _) (minimumIntegerBox N) ⊆
          (minimumIntegerBox N).filter Med ∪ (minimumIntegerBox N).filter Large from ?_)).trans
      (Finset.card_union_le _ _)
    intro s hs
    obtain ⟨hbox,p,hmp,hp,hd⟩ := Finset.mem_filter.mp hs
    simp only [Finset.mem_union,Finset.mem_filter]
    by_cases hpn : p ≤ 2*N+1
    · exact Or.inl ⟨hbox,p,hmp,hpn,hp,hd⟩
    · exact Or.inr ⟨hbox,p,lt_of_not_ge hpn,hp,hd⟩
  have hsplitQ : (minimumBoxCount Tail N : ℚ) ≤ minimumBoxCount Med N + minimumBoxCount Large N := by
    exact_mod_cast hsplit
  exact hsplitQ.trans (by linarith [hmed,hlarge])



end FourCubes.Minimum

end
