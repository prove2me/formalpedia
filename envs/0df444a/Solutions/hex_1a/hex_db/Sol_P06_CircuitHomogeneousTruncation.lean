-- Prove2me | solution 1 for P06_CircuitHomogeneousTruncation
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T09:50:16.897783+00:00
-- url     : https://prove2.me/submissions/866f802c-39a0-454c-a8c5-f4a544fa9ec7

import Definitions.hex_56.hex_9e.Def_P06_CircuitTruncationModel
import Mathlib.Algebra.MvPolynomial.Eval

namespace PitAuditCircuit

theorem layerAt_eq_scaled_coeff {s : Nat} (d : Nat) (c : Circuit s)
    (n : Nat) (hn : n < s) (k : Nat) (hk : k ≤ d) :
    layerAt d c n hn k = (evalScaledAt c n hn).coeff k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
      cases hgate : c ⟨n, hn⟩ with
      | zero =>
          rw [layerAt, evalScaledAt, hgate]
          simp
      | one =>
          rw [layerAt, evalScaledAt, hgate]
          simp [Polynomial.coeff_one]
      | input v =>
          rw [layerAt, evalScaledAt, hgate]
          by_cases hk0 : k = 0
          · subst k
            simp
          · by_cases hk1 : k = 1
            · subst k
              simp
            · have hne : ¬ 1 = k := fun h => hk1 h.symm
              simp [Polynomial.coeff_X, hne]
              exact hk1
      | add left right =>
          rw [layerAt, evalScaledAt, hgate]
          simp only [Polynomial.coeff_add]
          rw [ih left.val left.isLt (Nat.lt_trans left.isLt hn) k hk,
            ih right.val right.isLt (Nat.lt_trans right.isLt hn) k hk]
      | mul left right =>
          rw [layerAt, evalScaledAt, hgate]
          simp only [if_pos hk]
          rw [Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => Polynomial.coeff (evalScaledAt c left.val
                (Nat.lt_trans left.isLt hn)) i *
                Polynomial.coeff (evalScaledAt c right.val
                (Nat.lt_trans right.isLt hn)) j) k]
          apply Finset.sum_congr rfl
          intro j hj
          rw [ih left.val left.isLt (Nat.lt_trans left.isLt hn) j
              (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hk),
            ih right.val right.isLt (Nat.lt_trans right.isLt hn) (k - j)
              (Nat.le_trans (Nat.sub_le _ _) hk)]

theorem layersThrough_eq_scaledCoefficientTruncation {s : Nat} (d : Nat)
    (c : Circuit s) (out : Fin s) :
    layersThrough d c out = scaledCoefficientTruncation d c out := by
  unfold layersThrough scaledCoefficientTruncation
  apply Finset.sum_congr rfl
  intro k hk
  exact layerAt_eq_scaled_coeff d c out.val out.isLt k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem polynomial_eq_homogeneousTruncation_iff (d : Nat) (p : Poly) :
    p - homogeneousTruncation d p = 0 ↔ p.totalDegree ≤ d := by
  constructor
  · intro hzero
    have hEq : p = homogeneousTruncation d p := sub_eq_zero.mp hzero
    have hsupport : ∀ m ∈ p.support, m.sum (fun _ e => e) ≤ d := by
      intro m hm
      by_contra hnot
      have hgt : d < m.sum (fun _ e => e) := Nat.lt_of_not_ge hnot
      have hcoeff : MvPolynomial.coeff m p ≠ 0 := by
        simpa [MvPolynomial.mem_support_iff] using hm
      have hcoeffEq := congrArg (MvPolynomial.coeff m) hEq
      simp only [homogeneousTruncation, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_homogeneousComponent] at hcoeffEq
      have hsumzero :
          (∑ k ∈ Finset.range (d + 1),
            if m.degree = k then MvPolynomial.coeff m p else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkBound : k ≤ d :=
          Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hne : m.degree ≠ k := by
          intro h
          have hsum : m.sum (fun _ e => e) = k := by
            change (∑ i ∈ m.support, m i) = k
            exact h
          have hcontra : d < k := by simpa [hsum] using hgt
          exact (Nat.not_lt_of_ge hkBound) hcontra
        simp [hne]
      rw [hsumzero] at hcoeffEq
      exact hcoeff (by simpa using hcoeffEq)
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le hsupport
  · intro hdeg
    apply sub_eq_zero.mpr
    unfold homogeneousTruncation
    calc
      p = ∑ i ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.homogeneousComponent i p :=
        (MvPolynomial.sum_homogeneousComponent (φ := p)).symm
      _ = ∑ k ∈ Finset.range (d + 1),
          MvPolynomial.homogeneousComponent k p := by
        apply Finset.sum_subset
          (s₁ := Finset.range (p.totalDegree + 1))
          (s₂ := Finset.range (d + 1))
        · intro k hk
          exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le
              (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hdeg))
        · intro k hk hnot
          have hgt : p.totalDegree < k := by
            have hn : p.totalDegree + 1 ≤ k := Nat.le_of_not_gt (by
              intro hh
              exact hnot (Finset.mem_range.mpr hh))
            exact Nat.lt_of_succ_le hn
          exact MvPolynomial.homogeneousComponent_eq_zero (φ := p) (n := k) hgt

noncomputable def scalePolynomial (p : Poly) : Scaled :=
  MvPolynomial.eval₂ (algebraMap Coeff Scaled)
    (fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X) p

theorem scalePolynomial_monomial (m : ℕ →₀ ℕ) (a : Coeff) :
    scalePolynomial (MvPolynomial.monomial m a) =
      Polynomial.C (MvPolynomial.monomial m a) *
        Polynomial.X ^ (m.sum fun _ e => e) := by
  classical
  rw [scalePolynomial, MvPolynomial.eval₂_monomial, Finsupp.prod]
  have hterm (i : ℕ) :
      ((Polynomial.C (MvPolynomial.X i) : Scaled) * Polynomial.X) ^ m i =
        Polynomial.C ((MvPolynomial.X i) ^ m i) * Polynomial.X ^ m i := by
    rw [mul_pow, ← Polynomial.C_pow]
  rw [Finset.prod_congr rfl (fun i hi => hterm i)]
  rw [Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  have hC :
      (∏ i ∈ m.support, (Polynomial.C (MvPolynomial.X i ^ m i) : Scaled)) =
        (Polynomial.C (m.prod fun i e => MvPolynomial.X i ^ e) : Scaled) := by
    rw [Finsupp.prod]
    rw [← map_prod]
  rw [hC, MvPolynomial.monomial_eq]
  simp [Finsupp.sum, map_mul, mul_assoc]

theorem scalePolynomial_coeff (p : Poly) (k : Nat) :
    (scalePolynomial p).coeff k = MvPolynomial.homogeneousComponent k p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
      rw [scalePolynomial_monomial, Polynomial.coeff_C_mul_X_pow]
      have hdegree : m.degree = m.sum (fun _ e => e) := by
        change (∑ i ∈ m.support, m i) = m.sum (fun _ e => e)
        rfl
      have hh : (MvPolynomial.monomial m a).IsHomogeneous
          (m.sum fun _ e => e) := MvPolynomial.isHomogeneous_monomial a hdegree
      have hmem : MvPolynomial.monomial m a ∈
          MvPolynomial.homogeneousSubmodule ℕ Coeff (m.sum fun _ e => e) :=
        (MvPolynomial.mem_homogeneousSubmodule
          (m.sum fun _ e => e) (MvPolynomial.monomial m a)).mpr hh
      rw [MvPolynomial.homogeneousComponent_of_mem hmem]
  | add p q hp hq =>
      rw [show scalePolynomial (p + q) = scalePolynomial p + scalePolynomial q by
        simp [scalePolynomial]]
      rw [Polynomial.coeff_add, hp, hq]
      simp [MvPolynomial.homogeneousComponent]
theorem evalScaledAt_eq_scale_evalAt {s : Nat} (c : Circuit s)
    (n : Nat) (hn : n < s) :
    evalScaledAt c n hn = scalePolynomial (evalAt c n hn) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases hgate : c ⟨n, hn⟩ with
      | zero =>
          simp [evalScaledAt, evalAt, scalePolynomial, hgate]
      | one =>
          simp [evalScaledAt, evalAt, scalePolynomial, hgate]
      | input v =>
          simp [evalScaledAt, evalAt, scalePolynomial, hgate]
      | add left right =>
          rw [evalScaledAt, evalAt]
          simp only [hgate]
          rw [ih left.val left.isLt (Nat.lt_trans left.isLt hn),
            ih right.val right.isLt (Nat.lt_trans right.isLt hn)]
          simp [scalePolynomial]
      | mul left right =>
          rw [evalScaledAt, evalAt]
          simp only [hgate]
          rw [ih left.val left.isLt (Nat.lt_trans left.isLt hn),
            ih right.val right.isLt (Nat.lt_trans right.isLt hn)]
          simp [scalePolynomial]

theorem layerAt_eq_homogeneousComponent {s : Nat} (d : Nat) (c : Circuit s)
    (n : Nat) (hn : n < s) (k : Nat) (hk : k ≤ d) :
    layerAt d c n hn k = MvPolynomial.homogeneousComponent k (evalAt c n hn) := by
  rw [layerAt_eq_scaled_coeff d c n hn k hk,
    evalScaledAt_eq_scale_evalAt c n hn, scalePolynomial_coeff]

theorem layersThrough_eq_homogeneousTruncation {s : Nat} (d : Nat)
    (c : Circuit s) (out : Fin s) :
    layersThrough d c out = homogeneousTruncation d (evalAt c out.val out.isLt) := by
  unfold layersThrough homogeneousTruncation
  apply Finset.sum_congr rfl
  intro k hk
  exact layerAt_eq_homogeneousComponent d c out.val out.isLt k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem circuit_degree_truncation_iff {s : Nat} (d : Nat) (c : Circuit s)
    (out : Fin s) :
    evalAt c out.val out.isLt - layersThrough d c out = 0 ↔
      (evalAt c out.val out.isLt).totalDegree ≤ d := by
  rw [layersThrough_eq_homogeneousTruncation]
  exact polynomial_eq_homogeneousTruncation_iff d (evalAt c out.val out.isLt)


end PitAuditCircuit

theorem solution {s : ℕ} (d : ℕ)
    (c : PitAuditCircuit.Circuit s) (out : Fin s) :
    (∀ k ≤ d,
      PitAuditCircuit.layerAt d c out.val out.isLt k =
        MvPolynomial.homogeneousComponent k (PitAuditCircuit.evalAt c out.val out.isLt)) ∧
    (PitAuditCircuit.evalAt c out.val out.isLt - PitAuditCircuit.layersThrough d c out = 0 ↔
      (PitAuditCircuit.evalAt c out.val out.isLt).totalDegree ≤ d) := by
  exact ⟨fun k hk => PitAuditCircuit.layerAt_eq_homogeneousComponent d c out.val out.isLt k hk,
    PitAuditCircuit.circuit_degree_truncation_iff d c out⟩

#print axioms solution
