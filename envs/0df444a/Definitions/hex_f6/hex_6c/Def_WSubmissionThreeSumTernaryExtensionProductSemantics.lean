-- Prove2me | Definitions.hex_f6.hex_6c.Def_WSubmissionThreeSumTernaryExtensionProductSemantics
-- name    : WSubmissionThreeSumTernaryExtensionProductSemantics
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:14:27.05711+00:00
-- url     : https://prove2.me/theorems/f66ccf5a-d9f2-56ee-8ac8-0b4e46784444
-- title:
--   W module Submission.ThreeSum.TernaryExtensionProductSemantics
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_b9.hex_19.Def_WSubmissionThreeSumTernaryExtensionDecoded
import Definitions.hex_14.hex_90.Def_WSubmissionThreeSumLightPolynomialProductCheck
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! The physical modular coefficient loop computes genuine Fp polynomial products. -/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding

open Polynomial Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 3000000

def arrayPolynomial (n : ℕ) (a : ℕ → ℕ) : (ZMod p)[X] :=
  ∑ i ∈ range n, monomial i (a i : ZMod p)

theorem arrayPolynomial_coeff (n k : ℕ) (a : ℕ → ℕ) :
    (arrayPolynomial (p := p) n a).coeff k=if k<n then (a k : ZMod p) else 0 := by
  simp [arrayPolynomial,finsetSum_coeff,coeff_monomial]

theorem arrayPolynomial_product_coeff (n m k : ℕ) (a b : ℕ → ℕ) :
    (arrayPolynomial (p := p) n a*arrayPolynomial m b).coeff k=
      (LightPolynomialCoefficient.coefficient p a b n m k : ZMod p) := by
  simp only [arrayPolynomial,Finset.sum_mul,Finset.mul_sum,finsetSum_coeff,
    monomial_mul_monomial,coeff_monomial]
  simp only [LightPolynomialCoefficient.coefficient,ZMod.natCast_mod,
    LightPolynomialCoefficient.rawCoefficient,Nat.cast_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [LightPolynomialCoefficient.term,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero]
  by_cases h : i≤k ∧ k-i<m
  · rw [if_pos h]
    rw [sum_eq_single (k-i)]
    · simp [show i+(k-i)=k by omega]
    · intro j hj hne
      simp [show i+j≠k by omega]
    · intro hn
      exact False.elim (hn (mem_range.mpr h.2))
  · rw [if_neg h]
    apply sum_eq_zero
    intro j hj
    have hjm := mem_range.mp hj
    simp [show i+j≠k by omega]

theorem arrayPolynomial_eq_vector {d : ℕ} (a : Fin d → ZMod p) :
    arrayPolynomial d (fun i => if h : i<d then (a ⟨i,h⟩).val else 0)=
      vectorPolynomial a := by
  unfold arrayPolynomial vectorPolynomial
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [i.isLt]

theorem product_valid_coefficients (a b expected : ℕ → ℕ) (n m len : ℕ)
    (h : LightPolynomialProductCheck.Valid p a b expected n m len) :
    ∀ k<len, (arrayPolynomial (p := p) n a*arrayPolynomial m b).coeff k=
      (expected k : ZMod p) := by
  intro k hk
  rw [arrayPolynomial_product_coeff]
  have hh := h k hk
  change expected k=LightPolynomialCoefficient.coefficient p a b n m k at hh
  exact congrArg (fun z : ℕ => (z : ZMod p)) hh.symm

end ThreeSum.TernaryExtensionEncoding
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


