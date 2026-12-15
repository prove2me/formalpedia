-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P53.mixture_spectrum_nonneg_sum
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:05:26.887245+00:00
-- url     : https://prove2.me/submissions/720badf4-48ad-4974-9dae-fe2f090b5b9c

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39
open QAlgorithms.Papers.Independent.Intake100.P53

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem solution (M : BinaryProductModel) :
    (∀ k, 0 ≤ mixtureSpectrum M k) ∧ (∑ k, mixtureSpectrum M k) = 1 := by
  let s := M.p * (1 - M.q) + (1 - M.p) * M.q
  let t := M.p * M.q + (1 - M.p) * (1 - M.q)
  let d := 16 * M.e * (1 - M.e) * M.p * (1 - M.p) * M.q * (1 - M.q)
  have hp0 : 0 ≤ M.p := by linarith [M.p_lower]
  have hp1 : M.p ≤ 1 := M.p_upper
  have hq0 : 0 ≤ M.q := by linarith [M.q_lower]
  have hq1 : M.q ≤ 1 := M.q_upper
  have he0 : 0 ≤ M.e := M.e_lower
  have he1 : M.e ≤ 1 / 2 := M.e_upper
  have hs0 : 0 ≤ s := by
    dsimp [s]
    nlinarith [mul_nonneg hp0 (by linarith : 0 ≤ 1 - M.q),
      mul_nonneg (by linarith : 0 ≤ 1 - M.p) hq0]
  have ht0 : 0 ≤ t := by
    dsimp [t]
    nlinarith [mul_nonneg hp0 hq0,
      mul_nonneg (by linarith : 0 ≤ 1 - M.p) (by linarith : 0 ≤ 1 - M.q)]
  have hbase : 0 ≤ M.p * (1 - M.p) * M.q * (1 - M.q) := by
    nlinarith [mul_nonneg hp0 (by linarith : 0 ≤ 1 - M.p),
      mul_nonneg hq0 (by linarith : 0 ≤ 1 - M.q)]
  have h4e0 : 0 ≤ 4 * M.e * (1 - M.e) := by nlinarith [he0, he1]
  have h4e1 : 4 * M.e * (1 - M.e) ≤ 1 := by nlinarith [sq_nonneg (2 * M.e - 1), he0, he1]
  have hd : d = (4 * M.e * (1 - M.e)) *
      (4 * (M.p * (1 - M.p) * M.q * (1 - M.q))) := by
    dsimp [d]; ring
  have hsq : d ≤ s ^ 2 := by
    have hid : s ^ 2 - 4 * (M.p * (1 - M.p) * M.q * (1 - M.q)) = (M.p - M.q) ^ 2 := by
      dsimp [s]; ring
    have h4p : 4 * (M.p * (1 - M.p) * M.q * (1 - M.q)) ≤ s ^ 2 := by
      nlinarith [sq_nonneg (M.p - M.q)]
    have hprod : (4 * M.e * (1 - M.e)) *
        (4 * (M.p * (1 - M.p) * M.q * (1 - M.q))) ≤
        1 * (4 * (M.p * (1 - M.p) * M.q * (1 - M.q))) :=
      mul_le_mul_of_nonneg_right h4e1 (by nlinarith [hbase])
    have hprod2 : 1 * (4 * (M.p * (1 - M.p) * M.q * (1 - M.q))) ≤ s ^ 2 := by
      simpa using h4p
    rw [hd]
    exact le_trans hprod hprod2
  have ht2 : d ≤ t ^ 2 := by
    have hid : t ^ 2 - 4 * (M.p * (1 - M.p) * M.q * (1 - M.q)) = (M.p + M.q - 1) ^ 2 := by
      dsimp [t]; ring
    have h4p : 4 * (M.p * (1 - M.p) * M.q * (1 - M.q)) ≤ t ^ 2 := by
      nlinarith [sq_nonneg (M.p + M.q - 1)]
    have hprod : (4 * M.e * (1 - M.e)) *
        (4 * (M.p * (1 - M.p) * M.q * (1 - M.q))) ≤
        1 * (4 * (M.p * (1 - M.p) * M.q * (1 - M.q))) :=
      mul_le_mul_of_nonneg_right h4e1 (by nlinarith [hbase])
    have hprod2 : 1 * (4 * (M.p * (1 - M.p) * M.q * (1 - M.q))) ≤ t ^ 2 := by
      simpa using h4p
    rw [hd]
    exact le_trans hprod hprod2
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact mul_nonneg h4e0 (by nlinarith [hbase])
  have hsqr_s : Real.sqrt (s ^ 2 - d) ≤ s := by
    calc Real.sqrt (s ^ 2 - d) ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = s := Real.sqrt_sq hs0
  have hsqr_t : Real.sqrt (t ^ 2 - d) ≤ t := by
    calc Real.sqrt (t ^ 2 - d) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = t := Real.sqrt_sq ht0
  have hroot_s : ∀ k : Fin 2, 0 ≤ blockRoot s d k := by
    intro k
    unfold blockRoot
    by_cases hk : k = 0
    · simp [hk]; nlinarith [hsqr_s, Real.sqrt_nonneg (s ^ 2 - d), hs0]
    · have hk1 : k = 1 := by fin_cases k <;> simp_all
      simp [hk1]; nlinarith [hsqr_s, Real.sqrt_nonneg (s ^ 2 - d), hs0]
  have hroot_t : ∀ k : Fin 2, 0 ≤ blockRoot t d k := by
    intro k
    unfold blockRoot
    by_cases hk : k = 0
    · simp [hk]; nlinarith [hsqr_t, Real.sqrt_nonneg (t ^ 2 - d), ht0]
    · have hk1 : k = 1 := by fin_cases k <;> simp_all
      simp [hk1]; nlinarith [hsqr_t, Real.sqrt_nonneg (t ^ 2 - d), ht0]
  constructor
  · intro k
    fin_cases k
    · simpa [mixtureSpectrum, s, t, d] using hroot_s 0
    · simpa [mixtureSpectrum, s, t, d] using hroot_s 1
    · simpa [mixtureSpectrum, s, t, d] using hroot_t 0
    · simpa [mixtureSpectrum, s, t, d] using hroot_t 1
  · have hs_sum : blockRoot s d 0 + blockRoot s d 1 = s := by
      unfold blockRoot; simp; ring
    have ht_sum : blockRoot t d 0 + blockRoot t d 1 = t := by
      unfold blockRoot; simp; ring
    dsimp [mixtureSpectrum]
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [hs_sum]
    change s + blockRoot t d 0 + blockRoot t d 1 = 1
    calc s + blockRoot t d 0 + blockRoot t d 1
        = s + (blockRoot t d 0 + blockRoot t d 1) := by ring
      _ = s + t := by rw [ht_sum]
      _ = 1 := by dsimp [s, t]; ring

end
