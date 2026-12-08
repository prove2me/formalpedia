-- Prove2me | solution 1 for PPSLattice.PolyTimeOn.outputLength_le_pow_of_inputLength_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:54:03.376572+00:00
-- url     : https://prove2.me/submissions/8a901103-37cf-4ac2-837b-59cfcead88f5

import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn
import Theorems.hex_2f.hex_b8.Thm_ShiTM_exists_stepAux_stack_growth_bound
import Theorems.hex_ed.hex_2e.Thm_ShiTM_outputLength_le_of_outputsInTime
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Turing.TM2ComputableInPolyTime

/-- A polynomial-time machine's encoded output length has a uniform polynomial bound in
the length of its encoded input. This allows arbitrary encodings and input/output types. -/
theorem encodedOutputLength_le_polynomial
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2ComputableInPolyTime ea eb f) :
    ∃ p : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ p.eval (ea a).length := by
  let _ : Fintype M.tm.K := M.tm.kFin
  let _ : Fintype M.tm.Λ := M.tm.ΛFin
  obtain ⟨c, hc⟩ := ShiTM.exists_stepAux_stack_growth_bound M.tm.m
  refine ⟨Polynomial.X + Polynomial.C c * M.time, ?_⟩
  intro a
  simpa only [List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C_mul] using
    ShiTM.outputLength_le_of_outputsInTime c hc _ _ _ (M.outputsFun a)

end Turing.TM2ComputableInPolyTime

namespace PPSLattice

open QAlgorithms.Complexity

/-- When one polynomial-time machine maps every indexed input code to its output, a single
polynomial bounds all output lengths in terms of their respective input-code lengths. -/
theorem PolyTimeOn.encodedOutputLength_le_polynomial {ι : Type} {code out : ι → Str}
    (h : PolyTimeOn code out) : ∃ p : Polynomial ℕ, ∀ a, (out a).length ≤ p.eval (code a).length := by
  obtain ⟨f, ⟨M⟩, hf⟩ := h
  obtain ⟨p, hp⟩ := M.encodedOutputLength_le_polynomial
  exact ⟨p, fun a => hf a ▸ hp (code a)⟩

end PPSLattice

set_option autoImplicit false

namespace EncodedSize

/-- Compose a natural-coefficient polynomial bound with a power bound for the input size.
The lower bound on the base absorbs all fixed coefficients into one exponent. -/
theorem uniformPowBound_of_polynomial {ι : Type*}
    (p : Polynomial ℕ) (inputSize outputSize base : ι → ℕ) (d : ℕ)
    (hbase : ∀ a, 2 ≤ base a)
    (hinput : ∀ a, inputSize a ≤ base a ^ d)
    (houtput : ∀ a, outputSize a ≤ p.eval (inputSize a)) :
    ∃ c : ℕ, ∀ a, outputSize a ≤ base a ^ c := by
  classical
  refine ⟨p.eval 1 + d*p.natDegree, ?_⟩
  intro a
  have hcap (i : ℕ) (hi : i ∈ Finset.range (p.natDegree+1)) :
      inputSize a ^ i ≤ base a ^ (d*p.natDegree) := by
    calc
      _ ≤ (base a ^ d)^i := Nat.pow_le_pow_left (hinput a) i
      _ ≤ (base a ^ d)^p.natDegree :=
        Nat.pow_le_pow_right (Nat.pow_pos ((by decide : 0 < 2).trans_le (hbase a)))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := (pow_mul (base a) d p.natDegree).symm
  have hsum : (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i) = p.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  have hcoeff : p.eval 1 ≤ base a ^ p.eval 1 :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hbase a) _)
  calc
    outputSize a ≤ p.eval (inputSize a) := houtput a
    _ = ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * inputSize a ^ i :=
      Polynomial.eval_eq_sum_range _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * base a ^ (d*p.natDegree) :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hcap i hi)
    _ = p.eval 1 * base a ^ (d*p.natDegree) := by rw [←Finset.sum_mul,hsum]
    _ ≤ base a ^ p.eval 1 * base a ^ (d*p.natDegree) := Nat.mul_le_mul_right _ hcoeff
    _ = _ := (pow_add _ _ _).symm

end EncodedSize

open PPSLattice QAlgorithms.Complexity

theorem solution {ι : Type}
    {code out : ι → Str} (h : PolyTimeOn code out) (base : ι → ℕ) (d : ℕ)
    (hbase : ∀ a, 2 ≤ base a)
    (hinput : ∀ a, (code a).length ≤ base a ^ d) :
    ∃ c : ℕ, ∀ a, (out a).length ≤ base a ^ c := by
  obtain ⟨p, hp⟩ := h.encodedOutputLength_le_polynomial
  exact EncodedSize.uniformPowBound_of_polynomial p
    (fun a => (code a).length) (fun a => (out a).length) base d hbase hinput hp
