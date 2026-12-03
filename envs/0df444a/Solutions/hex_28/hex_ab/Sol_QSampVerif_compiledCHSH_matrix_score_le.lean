-- Prove2me | solution 1 for QSampVerif.compiledCHSH_matrix_score_le
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-02T20:47:59.586152+00:00
-- url     : https://prove2.me/submissions/0797579f-5981-4c11-acee-5bcc2d98a65e

import Definitions.hex_b8.hex_61.Def_QSampVerif_refMass

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder

/-- The real trace pairing of a CHSH observable and a subnormalized answer state. -/
noncomputable def chshExpect {A : Type*} [Fintype A]
    (X ρ : Matrix A A ℂ) : ℝ := (X * ρ).trace.re

private theorem chshExpect_add {A : Type*} [Fintype A] (X Y ρ : Matrix A A ℂ) :
    chshExpect (X + Y) ρ = chshExpect X ρ + chshExpect Y ρ := by
  simp [chshExpect, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private theorem chshExpect_smul {A : Type*} [Fintype A] (r : ℝ) (X ρ : Matrix A A ℂ) :
    chshExpect (r • X) ρ = r * chshExpect X ρ := by
  simp [chshExpect, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]

private theorem chshExpect_sum {A I : Type*} [Fintype A] [Fintype I]
    (X : Matrix A A ℂ) (ρ : I → Matrix A A ℂ) :
    chshExpect X (∑ i, ρ i) = ∑ i, chshExpect X (ρ i) := by
  simp only [chshExpect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

private theorem chshExpect_one {A : Type*} [Fintype A] [DecidableEq A] (ρ : Matrix A A ℂ) :
    chshExpect 1 ρ = ρ.trace.re := by simp [chshExpect]

private theorem chshCombination_square {A : Type*} [Fintype A] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF : F * F = 1) (hG : G * G = 1)
    (e : ℝ) (he : e * e = 1) :
    (G + e • F) * (G + e • F) = (2 : ℝ) • (1 : Matrix A A ℂ) + e • (G * F + F * G) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    hF, hG, he, one_smul, smul_add]
  module

/-- The anticommutator in the compiled CHSH sum of squares is the signed payoff
of an effect. The plus and minus squares certify both matrix inequalities. -/
theorem compiledCHSH_anticommutator_effect {A : Type*} [Fintype A] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) :
    let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (G * F + F * G))
    0 ≤ E ∧ E ≤ 1 := by
  let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (G * F + F * G))
  have hPos (e : ℝ) (he : e * e = 1) :
      ((1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + e • (G * F + F * G))).PosSemidef := by
    rw [← chshCombination_square F G hF hG e he]
    have h := (Matrix.posSemidef_conjTranspose_mul_self (G + e • F)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial, hF', hG'] using h
  refine ⟨(by simpa only [E, one_smul] using (hPos 1 (by norm_num)).nonneg), Matrix.le_iff.mpr ?_⟩
  have hc : (1 : Matrix A A ℂ) - E =
      (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (-1 : ℝ) • (G * F + F * G)) := by
    dsimp only [E]
    module
  rw [hc]
  exact hPos (-1) (by norm_num)

/-- The deviation of a rotated observable from the sign of the decoded answer. -/
noncomputable def chshResidual {A : Type*} [DecidableEq A]
    (F G : Matrix A A ℂ) (e s : ℝ) : Matrix A A ℂ :=
  (Real.sqrt 2)⁻¹ • (G + e • F) - s • 1

private theorem chshResidual_square {A : Type*} [Fintype A] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) (e s : ℝ) (he : e * e = 1) (hs : s * s = 1) :
    (chshResidual F G e s)ᴴ * chshResidual F G e s =
      (2 : ℝ) • (1 : Matrix A A ℂ) + (e / 2) • (G * F + F * G) +
        (-(Real.sqrt 2 * s)) • (G + e • F) := by
  have hScale : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
  have hTwice : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ))]
    nlinarith
  simp only [chshResidual, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, hF', hG']
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.one_mul,
    hs, one_smul, hScale, chshCombination_square F G hF hG e he]
  rw [show -(Real.sqrt 2 * s) = -((2 * (Real.sqrt 2)⁻¹) * s) by rw [hTwice]]
  module

/-- The sum-of-squares identity for the two sets of encrypted CHSH answers. The
answer signs may be tracked at any level of classical refinement. -/
theorem compiledCHSH_sum_of_squares {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) (ρ σ : I → Matrix A A ℂ)
    (s t : I → ℝ) (hs : ∀ i, s i * s i = 1) (ht : ∀ i, t i * t i = 1)
    (hρ : (∑ i, ρ i).trace.re = 1) (hσ : (∑ i, σ i).trace.re = 1) :
    let C := G * F + F * G
    let corr := (∑ i, s i * chshExpect (G + F) (ρ i)) + (∑ i, t i * chshExpect (G - F) (σ i))
    (∑ i, refMass (ρ i) (chshResidual F G 1 (s i))) +
      (∑ i, refMass (σ i) (chshResidual F G (-1) (t i))) =
      4 + (chshExpect C (∑ i, ρ i) - chshExpect C (∑ i, σ i)) / 2 - Real.sqrt 2 * corr := by
  let C := G * F + F * G
  have h (X : Matrix A A ℂ) (e r : ℝ) (he : e * e = 1) (hr : r * r = 1) :
      refMass X (chshResidual F G e r) = 2 * X.trace.re + (e / 2) * chshExpect C X +
        (-(Real.sqrt 2 * r)) * chshExpect (G + e • F) X := by
    unfold refMass
    rw [Matrix.trace_mul_comm (chshResidual F G e r * X), ← Matrix.mul_assoc,
      chshResidual_square F G hF' hG' hF hG e r he hr]
    change chshExpect _ X = _
    rw [chshExpect_add, chshExpect_add, chshExpect_smul, chshExpect_smul, chshExpect_smul, chshExpect_one]
  simp_rw [h _ (1 : ℝ) _ (by norm_num) (hs _), h _ (-1 : ℝ) _ (by norm_num) (ht _)]
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← chshExpect_sum, ← Complex.re_sum, ← Matrix.trace_sum, hρ, hσ]
  simp only [neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- The compiled parity game's winning probability from the answer ensembles for
Alice's two questions and Bob's two sign observables. -/
noncomputable def compiledCHSHWin {A I : Type*} [Fintype A] [Fintype I]
    (F G : Matrix A A ℂ) (ρ σ : I → Matrix A A ℂ) (s t : I → ℝ) : ℝ :=
  1 / 2 + ((∑ i, s i * chshExpect (G + F) (ρ i)) +
    (∑ i, t i * chshExpect (G - F) (σ i))) / 8

/-- An indistinguishability bound for the single anticommutator effect implies the
compiled Tsirelson bound. Positivity applies to every physical answer refinement. -/
theorem compiledCHSH_win_le {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) (ρ σ : I → Matrix A A ℂ)
    (s t : I → ℝ) (hs : ∀ i, s i * s i = 1) (ht : ∀ i, t i * t i = 1)
    (hρ : (∑ i, ρ i).trace.re = 1) (hσ : (∑ i, σ i).trace.re = 1)
    (hρpos : ∀ i, (ρ i).PosSemidef) (hσpos : ∀ i, (σ i).PosSemidef) (η : ℝ)
    (hHide :
      let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (G * F + F * G))
      |chshExpect E (∑ i, ρ i) - chshExpect E (∑ i, σ i)| ≤ η) :
    compiledCHSHWin F G ρ σ s t ≤ 1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2) := by
  let C := G * F + F * G
  let corr := (∑ i, s i * chshExpect (G + F) (ρ i)) + (∑ i, t i * chshExpect (G - F) (σ i))
  have hSquare := compiledCHSH_sum_of_squares F G hF' hG' hF hG ρ σ s t hs ht hρ hσ
  have hNonneg (X : Matrix A A ℂ) (hX : X.PosSemidef) (K : Matrix A A ℂ) : 0 ≤ refMass X K := by
    exact (Complex.nonneg_iff.mp (hX.mul_mul_conjTranspose_same K).trace_nonneg).1
  have hBound : 0 ≤ 4 + (chshExpect C (∑ i, ρ i) - chshExpect C (∑ i, σ i)) / 2 -
      Real.sqrt 2 * corr := by
    rw [← hSquare]
    exact add_nonneg (Finset.sum_nonneg fun i _ => hNonneg _ (hρpos i) _)
      (Finset.sum_nonneg fun i _ => hNonneg _ (hσpos i) _)
  simp only [chshExpect_smul, chshExpect_add, chshExpect_one, hρ, hσ] at hHide
  have hDiff : (chshExpect C (∑ i, ρ i) - chshExpect C (∑ i, σ i)) / 2 ≤ 2 * η := by
    have h := (le_abs_self _).trans hHide
    change (chshExpect (G * F + F * G) (∑ i, ρ i) -
      chshExpect (G * F + F * G) (∑ i, σ i)) / 2 ≤ 2 * η
    simp only [chshExpect_add]
    linarith
  have hRoot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hCorr : corr ≤ (4 + 2 * η) / Real.sqrt 2 :=
    (le_div_iff₀ hRoot).2 (by nlinarith only [hBound, hDiff])
  change 1 / 2 + corr / 8 ≤ _
  calc
    _ ≤ 1 / 2 + ((4 + 2 * η) / Real.sqrt 2) / 8 := by linarith
    _ = _ := by
      field_simp [hRoot.ne']
      nlinarith only [hsqrt]

end QSampVerif

open QSampVerif
open scoped Matrix MatrixOrder ComplexOrder

theorem solution {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) (ρ σ : I → Matrix A A ℂ)
    (s t : I → ℝ) (hs : ∀ i, s i * s i = 1) (ht : ∀ i, t i * t i = 1)
    (hρ : (∑ i, ρ i).trace.re = 1) (hσ : (∑ i, σ i).trace.re = 1)
    (hρpos : ∀ i, (ρ i).PosSemidef) (hσpos : ∀ i, (σ i).PosSemidef) (η : ℝ)
    (hHide :
      let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (G * F + F * G))
      |(E * (∑ i, ρ i)).trace.re - (E * (∑ i, σ i)).trace.re| ≤ η) :
    1 / 2 + ((∑ i, s i * ((G + F) * ρ i).trace.re) +
      (∑ i, t i * ((G - F) * σ i).trace.re)) / 8 ≤
        1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2) := by
  exact compiledCHSH_win_le F G hF' hG' hF hG ρ σ s t hs ht hρ hσ hρpos hσpos η hHide
