-- Prove2me | solution 1 for SymBoolFunc.dvd_X_pow_sub_one_of_empty_arc
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:15.980331+00:00
-- url     : https://prove2.me/submissions/e6fa4d35-24eb-4ddb-a2be-dd7a002b2ff7

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem abs_arg_exp_mul_I_le (θ : ℝ) : |Complex.arg (Complex.exp (θ * Complex.I))| ≤ |θ| := by
  by_cases h1 : -π < θ ∧ θ ≤ π
  · rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).mpr ⟨h1.1, by linarith [h1.2]⟩]
  · refine (Complex.abs_arg_le_pi _).trans ?_
    rcases not_and_or.mp h1 with h | h
    · rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith
    · rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

/-- Every modulus has a coprime residue within two of its midpoint. -/
theorem exists_coprime_near_midpoint (q : ℕ) :
    ∃ k : ℕ, k.Coprime q ∧ |2 * (k : ℝ) - q| ≤ 4 := by
  rcases Nat.even_or_odd q with hq | hq
  · obtain ⟨m, rfl⟩ := hq
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨a, rfl⟩ := hm
      refine ⟨a + a + 1, ?_, ?_⟩
      · rw [show a + a + (a + a) = 2 * (a + a) by omega]
        apply Nat.Coprime.mul_right
        · apply Nat.coprime_two_right.mpr
          exact ⟨a, by omega⟩
        · simp
      · push_cast
        rw [show 2 * ((a : ℝ) + a + 1) - (a + a + (a + a)) = 2 by ring]
        norm_num
    · refine ⟨m + 2, ?_, ?_⟩
      · rw [show m + m = 2 * m by omega]
        apply Nat.Coprime.mul_right
        · apply Nat.coprime_two_right.mpr
          obtain ⟨a, ha⟩ := hm
          exact ⟨a + 1, by omega⟩
        · simpa using hm.coprime_two_left
      · push_cast
        rw [show 2 * ((m : ℝ) + 2) - (m + m) = 4 by ring]
        norm_num
  · obtain ⟨m, rfl⟩ := hq
    refine ⟨m, ?_, ?_⟩
    · simp
    · push_cast
      rw [show 2 * (m : ℝ) - (2 * m + 1) = -1 by ring]
      norm_num

/-- At every positive order, a primitive root is at most `4π/q` from the arc center. -/
theorem exists_primitive_root_near_minus_one {q : ℕ} (hq : 0 < q) :
    ∃ θ : ℝ, IsPrimitiveRoot (arcPoint θ) q ∧ |θ| ≤ 4 * Real.pi / q := by
  obtain ⟨k, hk, hd⟩ := exists_coprime_near_midpoint q
  let θ := 2 * Real.pi * k / q - Real.pi
  refine ⟨θ, ?_, ?_⟩
  · have he : arcPoint θ = Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / q)) := by
      unfold arcPoint θ
      push_cast
      congr 1
      ring
    rw [he]
    exact Complex.isPrimitiveRoot_exp_of_coprime k q hq.ne' hk
  · have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have he : θ = Real.pi / q * (2 * k - q) := by dsimp [θ]; field_simp
    rw [he, abs_mul, abs_of_pos (div_pos Real.pi_pos hqR)]
    have h := mul_le_mul_of_nonneg_left hd (div_pos Real.pi_pos hqR).le
    convert h using 1 <;> try with_reducible_and_instances rfl
    ring

theorem rootAngle_arcPoint (θ : ℝ) : rootAngle (arcPoint θ) ≤ |θ| := by
  have h : -arcPoint θ = Complex.exp (θ * Complex.I) := by
    rw [arcPoint]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring_nf
  rw [rootAngle, h]
  exact abs_arg_exp_mul_I_le θ

/-- If no root of `P` has angle at most `1/384`, every cyclotomic factor has order below `4826`,
and `P ∣ (X^{Q₀} - 1)^d`. -/
theorem dvd_X_pow_sub_one_of_empty_arc__sol {P : ℚ[X]} {Q : ℤ[X]} {Q₀ : ℕ}
    (hQ₀ : ∀ q : ℕ, 1 ≤ q → q ≤ 4825 → q ∣ Q₀)
    (hQP : Q.map (Int.castRingHom ℚ) = P) (hcyc : IsCyclotomicProduct Q)
    (hempty : ∀ z ∈ (P.map (algebraMap ℚ ℂ)).roots, 1 / 384 < rootAngle z) :
    P ∣ (X ^ Q₀ - 1) ^ P.natDegree := by
  obtain ⟨s, hs, hQ⟩ := hcyc
  have hQne : Q ≠ 0 := by
    rw [hQ]
    exact Multiset.prod_ne_zero (by
      intro h
      obtain ⟨q, hq, h0⟩ := Multiset.mem_map.mp h
      exact (cyclotomic.monic q ℤ).ne_zero h0)
  have hPC : P.map (algebraMap ℚ ℂ) = Q.map (Int.castRingHom ℂ) := by
    rw [← hQP, Polynomial.map_map]
    congr 1
  have hPCne : P.map (algebraMap ℚ ℂ) ≠ 0 := by
    rw [hPC]; exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hQne
  -- every order is below `4826`
  have horder : ∀ q ∈ s, q ≤ 4825 := by
    intro q hq
    by_contra hcon
    push Not at hcon
    obtain ⟨θ, hprim, hθ⟩ := exists_primitive_root_near_minus_one (hs q hq)
    have hroot : (P.map (algebraMap ℚ ℂ)).IsRoot (arcPoint θ) := by
      have hdvd : cyclotomic q ℤ ∣ Q := by
        rw [hQ]; exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hq)
      have hdvd' : cyclotomic q ℂ ∣ P.map (algebraMap ℚ ℂ) := by
        rw [hPC, ← Polynomial.map_cyclotomic q (Int.castRingHom ℂ)]
        exact Polynomial.map_dvd _ hdvd
      exact (Polynomial.IsRoot.dvd (hprim.isRoot_cyclotomic (hs q hq)) hdvd')
    have hmem := (mem_roots hPCne).mpr hroot
    have h1 := hempty _ hmem
    have h2 := rootAngle_arcPoint θ
    have hq' : (4826 : ℝ) ≤ q := by exact_mod_cast hcon
    have h3 : 4 * Real.pi / q < 1 / 384 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      have := Real.pi_lt_d4
      nlinarith
    linarith
  -- divisibility over `ℤ`
  have hcard : Multiset.card s ≤ Q.natDegree := by
    rw [hQ, natDegree_multiset_prod_of_monic _ fun f hf ↦ by
      obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hf; exact cyclotomic.monic q ℤ]
    rw [Multiset.map_map]
    calc Multiset.card s = (s.map fun _ ↦ 1).sum := by simp
      _ ≤ _ := Multiset.sum_map_le_sum_map _ _ fun q hq ↦ by
          simp only [Function.comp_apply, natDegree_cyclotomic]
          exact Nat.totient_pos.mpr (hs q hq)
  have hdegQ : Q.natDegree = P.natDegree := by
    rw [← hQP, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have hZ : Q ∣ (X ^ Q₀ - 1) ^ P.natDegree := by
    refine dvd_trans ?_ (pow_dvd_pow _ (hcard.trans hdegQ.le))
    have hrep : (X ^ Q₀ - 1 : ℤ[X]) ^ Multiset.card s =
        (s.map fun _ ↦ (X ^ Q₀ - 1 : ℤ[X])).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate]
    rw [hQ, hrep]
    refine Multiset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
    obtain ⟨k, hk⟩ := hQ₀ q (hs q hq) (horder q hq)
    rw [hk]
    exact (cyclotomic.dvd_X_pow_sub_one q ℤ).trans (pow_one_sub_dvd_pow_mul_sub_one _ _ _)
  have h := Polynomial.map_dvd (Int.castRingHom ℚ) hZ
  rw [hQP, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_one] at h
  exact h

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.dvd_X_pow_sub_one_of_empty_arc__sol := @SymBoolFunc.dvd_X_pow_sub_one_of_empty_arc__sol
