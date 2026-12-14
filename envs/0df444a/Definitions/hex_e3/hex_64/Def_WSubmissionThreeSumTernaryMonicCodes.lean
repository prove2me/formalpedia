-- Prove2me | Definitions.hex_e3.hex_64.Def_WSubmissionThreeSumTernaryMonicCodes
-- name    : WSubmissionThreeSumTernaryMonicCodes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:14:55.496678+00:00
-- url     : https://prove2.me/theorems/e3640375-d3ce-5f37-8983-b4f85d577509
-- title:
--   W module Submission.ThreeSum.TernaryMonicCodes
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_d4.hex_d2.Def_WSubmissionThreeSumTernaryCoefficientCodes
import Definitions.hex_f6.hex_6c.Def_WSubmissionThreeSumTernaryExtensionProductSemantics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! The concrete monic code is exactly the low coefficient code plus p^degree. -/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding
open Polynomial Finset
variable {p : ℕ} [Fact p.Prime]

def monicVector {d : ℕ} (a : Fin d → ZMod p) : Fin (d+1) → ZMod p :=
  Fin.lastCases 1 a

theorem monicVector_code {d : ℕ} (a : Fin d → ZMod p) :
    coefficientCode (monicVector a)=coefficientCode a+p^d := by
  unfold coefficientCode
  rw [List.ofFn_succ_last]
  simp [monicVector,Nat.ofDigits_append,ZMod.val_one,
    Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]

theorem monicVector_polynomial {d : ℕ} (a : Fin d → ZMod p) :
    vectorPolynomial (monicVector a)=monicCandidate a := by
  unfold vectorPolynomial monicCandidate
  rw [Fin.sum_univ_castSucc]
  simp [monicVector,vectorPolynomial,monomial_one_right_eq_X_pow,add_comm]

theorem decode_monic_code {d code : ℕ} (hc : code<p^d) :
    coefficientVector (p := p) (d+1) (code+p^d)=monicVector (coefficientVector d code) := by
  have he : coefficientCode (monicVector (coefficientVector (p := p) d code))=code+p^d := by
    rw [monicVector_code,code_coefficientVector hc]
  rw [← he,coefficientVector_code]

theorem arrayPolynomial_as_vector (n : ℕ) (a : ℕ → ℕ) :
    arrayPolynomial (p := p) n a=vectorPolynomial (fun i : Fin n => (a i.val : ZMod p)) := by
  unfold arrayPolynomial vectorPolynomial
  rw [← Fin.sum_univ_eq_sum_range]

theorem actual_monic_polynomial {d code : ℕ} (hc : code<p^d) :
    arrayPolynomial (p := p) (d+1) (fun k => (code+p^d)/p^k%p)=monicOfCode d code := by
  rw [arrayPolynomial_as_vector]
  change vectorPolynomial (coefficientVector (d+1) (code+p^d))=monicOfCode d code
  rw [decode_monic_code hc,monicVector_polynomial]
  rfl

theorem decode_field_code {f : (ZMod p)[X]} (hf : f.Monic) (code : Fin (p^f.natDegree)) :
    coefficients hf ((encodedEquiv hf).symm code)=coefficientVector f.natDegree code.val := by
  have he : encode hf ((encodedEquiv hf).symm code)=code.val :=
    congrArg Fin.val ((encodedEquiv hf).apply_symm_apply code)
  have h := decode_encoded hf ((encodedEquiv hf).symm code)
  rw [he] at h
  exact h.symm

end ThreeSum.TernaryExtensionEncoding
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


