-- Prove2me | solution 1 for SignSymRat.Hierarchy.symmetrization
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:30:48.71912+00:00
-- url     : https://prove2.me/submissions/7a0b2694-ad99-4b8a-9fb3-aac962339871

import Definitions.hex_02.hex_0f.Def_SignSymRat_Hierarchy_SignSym
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MvPolynomial
open SignSymRat.Hierarchy

private theorem sign_product {n : ℕ} (r : Fin n → ZMod 2) (α : Fin n →₀ ℕ) :
    (∏ i : Fin n, ((-1 : ℝ) ^ (r i).val) ^ α i) = (-1 : ℝ) ^ (pair r α).val := by
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hpair : ((∑ i : Fin n, (r i).val * α i : ℕ) : ZMod 2) = pair r α := by
    simp [pair, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [neg_one_pow_eq_pow_mod_two, ← ZMod.val_natCast 2, hpair]

private theorem theta_monomial {n : ℕ} (r : Fin n → ZMod 2) (α : Fin n →₀ ℕ) (c : ℝ) :
    theta r (monomial α c) = C ((-1 : ℝ) ^ (pair r α).val) * monomial α c := by
  unfold theta
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod, sign_product]
  change C c * (C ((-1 : ℝ) ^ (pair r α).val) * _) = _
  ring

private theorem theta_fixed {n : ℕ} (r : Fin n → ZMod 2) (f : MvPolynomial (Fin n) ℝ)
    (h : ∀ α ∈ f.support, pair r α = 0) : theta r f = f := by
  conv_lhs => rw [f.as_sum]
  unfold theta
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  apply Finset.sum_congr rfl
  intro α hα
  change theta r (monomial α (coeff α f)) = _
  rw [theta_monomial, h α hα]
  simp

private theorem eval_theta {n : ℕ} (r : Fin n → ZMod 2)
    (f : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (theta r f) = eval (flip r x) f := by
  unfold theta
  rw [MvPolynomial.map_aeval]
  congr 1
  ext i <;> simp [SignSymRat.Hierarchy.flip]

private theorem flip_involutive {n : ℕ} (r : Fin n → ZMod 2) :
    Function.Involutive (flip r) := by
  intro x
  ext i
  dsimp [SignSymRat.Hierarchy.flip]
  have h : ((-1 : ℝ) ^ (r i).val) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [← mul_assoc, ← pow_two, h, one_mul]
private theorem pair_add {n : ℕ} (r s : Fin n → ZMod 2) (α : Fin n →₀ ℕ) :
    pair (r + s) α = pair r α + pair s α := by
  simp [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem pair_sub {n : ℕ} (r s : Fin n → ZMod 2) (α : Fin n →₀ ℕ) :
    pair (r - s) α = pair r α - pair s α := by
  simp [pair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem sign_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

private theorem sign_sum_zero {n : ℕ} (A : Finset (Fin n →₀ ℕ))
    (α : Fin n →₀ ℕ) (hα : α ∉ symClosure A) :
    (∑ r ∈ signSym A, (-1 : ℝ) ^ (pair r α).val) = 0 := by
  classical
  simp only [symClosure, Set.mem_setOf_eq, not_forall] at hα
  obtain ⟨r0, hα⟩ := hα
  have hr0 : r0 ∈ signSym A := by tauto
  have hp0 : pair r0 α ≠ 0 := by tauto
  have hval : (pair r0 α).val = 1 := by
    have hlt := (pair r0 α).val_lt
    have hne := (ZMod.val_eq_zero (pair r0 α)).not.mpr hp0
    omega
  have hperm : (∑ r ∈ signSym A, (-1 : ℝ) ^ (pair (r + r0) α).val) =
      ∑ r ∈ signSym A, (-1 : ℝ) ^ (pair r α).val := by
    apply Finset.sum_bij (fun r _ => r + r0)
    · intro r hr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro β hβ
      rw [pair_add, (Finset.mem_filter.mp hr).2 β hβ,
        (Finset.mem_filter.mp hr0).2 β hβ, add_zero]
    · intro r hr s hs hrs
      exact add_right_cancel hrs
    · intro r hr
      refine ⟨r - r0, ?_, sub_add_cancel r r0⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro β hβ
      rw [pair_sub, (Finset.mem_filter.mp hr).2 β hβ,
        (Finset.mem_filter.mp hr0).2 β hβ, sub_self]
    · intro r hr
      rfl
  have hneg : (∑ r ∈ signSym A, (-1 : ℝ) ^ (pair (r + r0) α).val) =
      -(∑ r ∈ signSym A, (-1 : ℝ) ^ (pair r α).val) := by
    simp_rw [pair_add, sign_add, hval]
    simp
  linarith

private theorem theta_coeff {n : ℕ} (r : Fin n → ZMod 2)
    (f : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    coeff α (theta r f) = (-1 : ℝ) ^ (pair r α).val * coeff α f := by
  classical
  conv_lhs => rw [f.as_sum]
  unfold theta
  rw [map_sum, coeff_sum]
  change (∑ β ∈ f.support, coeff α (theta r (monomial β (coeff β f)))) = _
  simp_rw [theta_monomial, coeff_C_mul, coeff_monomial, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

theorem solution {n : ℕ} (A : Finset (Fin n →₀ ℕ)) :
    (∀ α : Fin n →₀ ℕ, α ∉ symClosure A →
      (∑ r ∈ signSym A, theta r (monomial α (1 : ℝ))) = 0) ∧
    (∀ h : MvPolynomial (Fin n) ℝ, SupportedIn (symClosure A) (symAvg A h)) := by
  classical
  constructor
  · intro α hα
    simp_rw [theta_monomial]
    rw [← Finset.sum_mul, ← map_sum, sign_sum_zero A α hα, map_zero, zero_mul]
  · intro h α hα
    by_contra hnot
    have hz : coeff α (symAvg A h) = 0 := by
      rw [symAvg, coeff_smul, coeff_sum]
      simp_rw [theta_coeff]
      rw [← Finset.sum_mul, sign_sum_zero A α hnot, zero_mul, smul_zero]
    exact (mem_support_iff.mp hα) hz
