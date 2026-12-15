-- Prove2me | solution 1 for QCloneFan.eq_362
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:31:25.336373+00:00
-- url     : https://prove2.me/submissions/257d4a67-6aae-4c76-9e70-7fba865436bd

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

open QCloneFan

theorem solution :
    let aH : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
    let aV : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1
    let bH : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2
    let bV : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 3
    let C : ℝ → MvPolynomial (Fin 4) ℂ := fun z => MvPolynomial.C (z : ℂ)
    aH * (aH * bH + aV * bV) =
      C (Real.sqrt 3) * (C (Real.sqrt (2 / 3)) * (C (1 / Real.sqrt 2) * aH ^ 2) * bH +
        C (Real.sqrt (1 / 3)) * (aH * aV) * bV) ∧
    C (1 / Real.sqrt 3) * aH * (aH * bH + aV * bV) =
      C (Real.sqrt (2 / 3)) * (C (1 / Real.sqrt 2) * aH ^ 2) * bH +
        C (Real.sqrt (1 / 3)) * (aH * aV) * bV ∧
    C (1 / Real.sqrt 3) * aV * (aH * bH + aV * bV) =
      C (Real.sqrt (2 / 3)) * (C (1 / Real.sqrt 2) * aV ^ 2) * bV +
        C (Real.sqrt (1 / 3)) * (aH * aV) * bH ∧
    fockToQubit (C (1 / Real.sqrt 3) * aH * (aH * bH + aV * bV)) = bhU0 ∧
    fockToQubit (C (1 / Real.sqrt 3) * aV * (aH * bH + aV * bV)) = bhU1 := by
  intro aH aV bH bV C
  have s2 : 0 < Real.sqrt 2 := by positivity
  have s3 : 0 < Real.sqrt 3 := by positivity
  have r23 : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 := Real.sqrt_div' 2 (by norm_num)
  have r13 : Real.sqrt (1 / 3) = 1 / Real.sqrt 3 := by
    rw [Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
  have hC : ∀ a b : ℝ, C a * C b = C (a * b) := by
    intro a b; simp only [C]; push_cast; rw [MvPolynomial.C_mul]
  have hC1 : C 1 = 1 := by simp [C]
  have e1 : C (Real.sqrt 3) * C (Real.sqrt (2 / 3)) * C (1 / Real.sqrt 2) = 1 := by
    rw [hC, hC, ← hC1, r23]; congr 1; field_simp
  have e2 : C (Real.sqrt 3) * C (Real.sqrt (1 / 3)) = 1 := by
    rw [hC, ← hC1, r13]; congr 1; field_simp
  have e3 : C (Real.sqrt (2 / 3)) * C (1 / Real.sqrt 2) = C (1 / Real.sqrt 3) := by
    rw [hC, r23]; congr 1; field_simp
  have e4 : C (Real.sqrt (1 / 3)) = C (1 / Real.sqrt 3) := by rw [r13]
  have h6 : ((Real.sqrt 6 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]; push_cast; ring
  have mH : C (1 / Real.sqrt 3) * aH * (aH * bH + aV * bV) =
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 2 1) ((1 / Real.sqrt 3 : ℝ) : ℂ) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1)
        ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
    simp only [C, aH, aV, bH, bV, MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul, mul_add, mul_one]
    rw [← add_assoc (Finsupp.single (0 : Fin 4) 1) (Finsupp.single 0 1), ← Finsupp.single_add,
      ← add_assoc (Finsupp.single (0 : Fin 4) 1) (Finsupp.single 1 1)]
  have mV : C (1 / Real.sqrt 3) * aV * (aH * bH + aV * bV) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1)
        ((1 / Real.sqrt 3 : ℝ) : ℂ) +
      MvPolynomial.monomial (Finsupp.single 1 2 + Finsupp.single 3 1) ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
    simp only [C, aH, aV, bH, bV, MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul, mul_add, mul_one]
    rw [← add_assoc (Finsupp.single (1 : Fin 4) 1) (Finsupp.single 1 1), ← Finsupp.single_add,
      ← add_assoc (Finsupp.single (1 : Fin 4) 1) (Finsupp.single 0 1),
      add_comm (Finsupp.single (1 : Fin 4) 1) (Finsupp.single 0 1)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-(aH ^ 2 * bH)) * e1 - (aH * aV * bV) * e2
  · linear_combination (-(aH ^ 2 * bH)) * e3 - (aH * aV * bV) * e4
  · linear_combination (-(aV ^ 2 * bV)) * e3 - (aH * aV * bH) * e4
  · rw [mH]
    funext ⟨⟨i, j⟩, r⟩
    fin_cases i <;> fin_cases j <;> fin_cases r <;>
      simp [fockToQubit, bhU0, MvPolynomial.coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ] <;>
      (try rw [h6]) <;> ring
  · rw [mV]
    funext ⟨⟨i, j⟩, r⟩
    fin_cases i <;> fin_cases j <;> fin_cases r <;>
      simp [fockToQubit, bhU1, MvPolynomial.coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ] <;>
      (try rw [h6]) <;> ring
